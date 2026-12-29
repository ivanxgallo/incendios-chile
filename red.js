/* Red de incendios: construye el grafo y calcula sus métricas.
   En la página corre en segundo plano (Web Worker), para no congelar el mapa.

   Nodos:   celdas de una grilla con al menos un incendio.
   Enlaces: pares de incendios que cumplen la regla elegida, del más antiguo al más reciente.
   Peso:    cuántas veces se repite el enlace entre las mismas dos celdas.
   Distancia y tiempo de un enlace: promedio sobre los pares de incendios que lo forman. */

const KM = 111.195;              // km por grado de latitud
const RAD = Math.PI / 180;
const MAX_PARES = 4e7, MAX_ENLACES = 3e6;

function distancia(a, b) {       // haversine, en km
  const s = Math.sin((b.lat - a.lat) * RAD / 2), t = Math.sin((b.lon - a.lon) * RAD / 2);
  return 2 * 6371 * Math.asin(Math.sqrt(s * s + Math.cos(a.lat * RAD) * Math.cos(b.lat * RAD) * t * t));
}

/* ev: [{lat, lon, t (horas), ha}] ordenados por tiempo
   op: {alto, ancho (km), tipo: 'secuencial'|'tiempo'|'distancia'|'ambos', horas, km, dirigida, auto} */
function construir(ev, op) {
  // --- Nodos. El ancho en grados se corrige por latitud, para que la celda mida lo pedido en km
  const dLat = op.alto / KM, indice = new Map(), nodos = [];
  const celda = ev.map(e => {
    const f = Math.floor(e.lat / dLat), lat = (f + .5) * dLat;
    const dLon = op.ancho / (KM * Math.cos(lat * RAD)), c = Math.floor(e.lon / dLon);
    const clave = f + '_' + c;
    let n = indice.get(clave);
    if (n === undefined) {
      n = nodos.length;
      indice.set(clave, n);
      nodos.push({ lat, lon: (c + .5) * dLon, incendios: 0, ha: 0 });
    }
    nodos[n].incendios++;
    nodos[n].ha += e.ha || 0;
    return n;
  });

  // --- Enlaces
  const N = nodos.length, indiceE = new Map(), enlaces = [], distancias = [], tiempos = [];
  // Salidas y entradas de cada celda contando también los pares dentro de la misma celda:
  // son la base para calcular cuántas repeticiones daría el azar
  const sale = new Float64Array(N), entra = new Float64Array(N);
  let pares = 0;
  const unir = (i, j, d) => {
    if (++pares > MAX_PARES) throw new Error('demasiados');
    let a = celda[i], b = celda[j];
    sale[a]++; entra[b]++;
    if (a === b && !op.auto) return;
    if (!op.dirigida && a > b) [a, b] = [b, a];
    const k = a * N + b;
    let e = indiceE.get(k);
    if (e === undefined) {
      e = enlaces.length;
      if (e >= MAX_ENLACES) throw new Error('demasiados');
      indiceE.set(k, e);
      enlaces.push([a, b, 0]); distancias.push(0); tiempos.push(0);
    }
    enlaces[e][2]++;
    distancias[e] += d ?? distancia(ev[i], ev[j]);
    tiempos[e] += ev[j].t - ev[i].t;
  };
  const horas = op.horas ?? Infinity, km = op.km ?? Infinity;
  if (op.tipo === 'secuencial') {
    for (let i = 1; i < ev.length; i++) if (ev[i].t - ev[i - 1].t <= horas) unir(i - 1, i);
  } else if (op.tipo === 'distancia') {
    // Cajas de lado >= km: solo hay que mirar las vecinas
    const cajas = new Map(), g = km / KM * 1.001;
    const cosMin = Math.cos(ev.reduce((m, e) => Math.max(m, Math.abs(e.lat)), 0) * RAD);
    const gx = g / cosMin;
    ev.forEach((e, j) => {
      const f = Math.floor(e.lat / g), c = Math.floor(e.lon / gx);
      for (let df = -1; df <= 1; df++) for (let dc = -1; dc <= 1; dc++)
        for (const i of cajas.get((f + df) + '_' + (c + dc)) || []) {
          const d = distancia(ev[i], e);
          if (d <= km) unir(i, j, d);
        }
      const k = f + '_' + c;
      cajas.has(k) ? cajas.get(k).push(j) : cajas.set(k, [j]);
    });
  } else {
    const limite = op.tipo === 'ambos' ? km : Infinity;
    let revisados = 0;
    for (let i = 0; i < ev.length; i++)
      for (let j = i + 1; j < ev.length && ev[j].t - ev[i].t <= horas; j++) {
        if (++revisados > 1e9) throw new Error('demasiados');
        const d = distancia(ev[i], ev[j]);
        if (d <= limite) unir(i, j, d);
      }
  }
  const enlace = {
    peso: enlaces.map(l => l[2]),
    distancia: distancias.map((d, e) => d / enlaces[e][2]),
    tiempo: tiempos.map((t, e) => t / enlaces[e][2])
  };
  let significativos = null;
  if (op.tipo === 'secuencial' && pares) {
    const x = exceso(enlaces, sale, entra, pares, N, op);
    enlace.esperado = x.esperado; enlace.exceso = x.exceso; significativos = x.significativos;
  }
  return { nodos, enlaces, enlace, significativos };
}

/* ¿El enlace se repite más que al azar? Solo para la regla secuencial.
   Si los incendios se barajaran, el paso de A a B ocurriría en promedio
   salidas(A) * entradas(B) / total veces, con distribución aproximadamente de Poisson.
   exceso = -log10 P(repetirse tantas veces o más). El umbral corrige por comparaciones
   múltiples (Benjamini-Hochberg, 5 %) contando todos los pares posibles de celdas. */
function log10Cola(w, l) {       // log10 P(X >= w), X ~ Poisson(l)
  if (w <= l) {                  // Cola grande: conviene 1 - P(X < w)
    let t = Math.exp(-l), s = 0;
    for (let k = 0; k < w; k++) { s += t; t *= l / (k + 1); }
    if (s < .999) return Math.log10(1 - s);
  }
  let logT = w * Math.log(l) - l, r = 1, s = 1;
  for (let k = 2; k <= w; k++) logT -= Math.log(k);
  for (let k = w + 1; r > 1e-17 * s; k++) { r *= l / k; s += r; }
  return Math.min(0, (logT + Math.log(s)) / Math.LN10);
}
function exceso(enlaces, sale, entra, total, N, op) {
  const esperado = enlaces.map(([a, b]) => op.dirigida || a === b ? sale[a] * entra[b] / total
    : (sale[a] * entra[b] + sale[b] * entra[a]) / total);
  const valor = enlaces.map((l, e) => Math.abs(log10Cola(l[2], esperado[e])));
  const posibles = op.dirigida ? N * (N - 1) + (op.auto ? N : 0) : N * (N - 1) / 2 + (op.auto ? N : 0);
  const orden = valor.map((x, e) => e).sort((i, j) => valor[j] - valor[i]);
  let n = 0;
  orden.forEach((e, i) => { if (-valor[e] <= Math.log10(.05 * (i + 1) / posibles)) n = i + 1; });
  const significativos = new Array(enlaces.length).fill(false);
  for (let i = 0; i < n; i++) significativos[orden[i]] = true;
  return { esperado, exceso: valor, significativos };
}

// Listas de vecinos compactas, sin autoenlaces. id guarda a qué enlace corresponde cada vecino
function vecinos(N, enlaces, ambos) {
  const ini = new Int32Array(N + 1);
  for (const [a, b] of enlaces) if (a !== b) { ini[a + 1]++; if (ambos) ini[b + 1]++; }
  for (let i = 0; i < N; i++) ini[i + 1] += ini[i];
  const pos = ini.slice(), v = new Int32Array(ini[N]), id = new Int32Array(ini[N]);
  enlaces.forEach(([a, b], e) => {
    if (a === b) return;
    id[pos[a]] = e; v[pos[a]++] = b;
    if (ambos) { id[pos[b]] = e; v[pos[b]++] = a; }
  });
  return { ini, v, id };
}

function metricas({ nodos, enlaces }, dirigida) {
  const N = nodos.length, cero = () => new Array(N).fill(0);
  const entrada = cero(), salida = cero(), grado = cero(), fuerza = cero(), clustering = cero();
  let autoenlaces = 0;
  for (const [a, b, p] of enlaces) {
    salida[a]++; entrada[b]++; grado[a]++; grado[b]++; fuerza[a] += p; fuerza[b] += p;
    if (a === b) autoenlaces++;
  }
  // Clustering sobre la red sin dirección ni autoenlaces
  const vistos = new Set(), simples = [];
  for (const [a, b] of enlaces) {
    const k = Math.min(a, b) * N + Math.max(a, b);
    if (a !== b && !vistos.has(k)) { vistos.add(k); simples.push([a, b]); }
  }
  const { ini, v } = vecinos(N, simples, true), marca = new Int32Array(N).fill(-1);
  let cerrados = 0, posibles = 0;
  const cercanos = Array.from({ length: N }, (_, i) => ini[i + 1] - ini[i]);
  for (let i = 0; i < N; i++) {
    const k = ini[i + 1] - ini[i];
    if (k < 2) continue;
    for (let q = ini[i]; q < ini[i + 1]; q++) marca[v[q]] = i;
    let t = 0;
    for (let q = ini[i]; q < ini[i + 1]; q++)
      for (let r = ini[v[q]]; r < ini[v[q] + 1]; r++) if (marca[v[r]] === i) t++;
    clustering[i] = t / (k * (k - 1));
    cerrados += t; posibles += k * (k - 1);
  }
  // Asortatividad, sobre la misma red sin dirección ni autoenlaces.
  // knn: grado promedio de los vecinos. r: correlación entre los grados de los extremos de cada enlace.
  // pendiente: exponente mu del ajuste knn(k) ~ k^mu en log-log, sobre el promedio de knn para cada k.
  // Cada punto pesa según sus extremos de enlace (nodos * k), que es lo que fija su precisión.
  // Ajustar nodo a nodo sesga mu hacia arriba, porque promedia logaritmos de valores muy ruidosos
  const knn = cercanos.map((k, i) => {
    let s = 0;
    for (let q = ini[i]; q < ini[i + 1]; q++) s += cercanos[v[q]];
    return k ? s / k : 0;
  });
  let sk = 0, sk2 = 0, sk3 = 0, skk = 0;
  cercanos.forEach((k, i) => { sk += k; sk2 += k * k; sk3 += k ** 3; skk += k * k * knn[i]; });
  const varianza = sk3 * sk - sk2 * sk2;
  const asortatividad = varianza > 1e-9 * sk3 * sk ? (skk * sk - sk2 * sk2) / varianza : null;
  const porK = new Map();
  cercanos.forEach((k, i) => { if (k) { const q = porK.get(k) || [0, 0]; q[0] += knn[i]; q[1]++; porK.set(k, q); } });
  const xy = [...porK].map(([k, [t, n]]) => [Math.log(k), Math.log(t / n), n * k]);
  let ajuste = null;
  if (xy.length > 2) {
    const suma = f => xy.reduce((s, p) => s + p[2] * f(p), 0), W = suma(() => 1);
    const mx = suma(p => p[0]) / W, my = suma(p => p[1]) / W, sxx = suma(p => (p[0] - mx) ** 2);
    const mu = suma(p => (p[0] - mx) * (p[1] - my)) / sxx, c = my - mu * mx;
    ajuste = { mu, c, error: Math.sqrt(suma(p => (p[1] - c - mu * p[0]) ** 2) / (xy.length - 2) / sxx) };
  }
  // Componente gigante (sin considerar dirección)
  const comp = new Int32Array(N).fill(-1);
  let componentes = 0, gigante = 0;
  for (let s = 0; s < N; s++) {
    if (comp[s] >= 0) continue;
    const pila = [s]; comp[s] = componentes; let n = 0;
    while (pila.length) {
      const a = pila.pop(); n++;
      for (let q = ini[a]; q < ini[a + 1]; q++) if (comp[v[q]] < 0) { comp[v[q]] = componentes; pila.push(v[q]); }
    }
    componentes++; gigante = Math.max(gigante, n);
  }
  const dist = new Map();
  for (const k of grado) dist.set(k, (dist.get(k) || 0) + 1);
  let entropia = 0;
  for (const n of dist.values()) entropia -= n / N * Math.log2(n / N);
  const E = enlaces.length, propios = E - autoenlaces;
  return {
    nodo: { grado, entrada, salida, fuerza, clustering, knn }, cercanos,
    asortatividad: { r: asortatividad, neutro: sk ? sk2 / sk : 0, ajuste },
    global: {
      nodos: N, enlaces: E, autoenlaces,
      densidad: N > 1 ? propios * (dirigida ? 1 : 2) / (N * (N - 1)) : 0,
      gradoMedio: 2 * E / N, entropia: Math.abs(entropia),
      clustering: clustering.reduce((a, b) => a + b, 0) / N,
      transitividad: posibles ? cerrados / posibles : 0,
      componentes, gigante: gigante / N
    },
    distribucion: [...dist].sort((a, b) => a[0] - b[0])
  };
}

// Algoritmo de Brandes, sin pesos, normalizado entre 0 y 1. Devuelve la de nodos y la de enlaces
function intermediacion(N, enlaces, dirigida, avisar) {
  const { ini, v, id } = vecinos(N, enlaces, !dirigida), B = new Float64Array(N), BE = new Float64Array(enlaces.length);
  const D = new Int32Array(N), S = new Float64Array(N), dep = new Float64Array(N), cola = new Int32Array(N);
  let reloj = Date.now();
  for (let s = 0; s < N; s++) {
    D.fill(-1); S.fill(0); dep.fill(0);
    D[s] = 0; S[s] = 1; cola[0] = s;
    let h = 0, t = 1;
    while (h < t) {
      const a = cola[h++];
      for (let q = ini[a]; q < ini[a + 1]; q++) {
        const b = v[q];
        if (D[b] < 0) { D[b] = D[a] + 1; cola[t++] = b; }
        if (D[b] === D[a] + 1) S[b] += S[a];
      }
    }
    for (let i = t - 1; i >= 0; i--) {
      const a = cola[i];
      for (let q = ini[a]; q < ini[a + 1]; q++) {
        const b = v[q];
        if (D[b] === D[a] + 1) { const c = S[a] / S[b] * (1 + dep[b]); dep[a] += c; BE[id[q]] += c; }
      }
      if (a !== s) B[a] += dep[a];
    }
    if (avisar && Date.now() - reloj > 200) { reloj = Date.now(); avisar((s + 1) / N); }
  }
  const norma = N > 2 ? 1 / ((N - 1) * (N - 2)) : 0, normaE = N > 1 ? 1 / (N * (N - 1)) : 0;
  return { nodo: Array.from(B, x => x * norma), enlace: Array.from(BE, x => x * normaE) };
}

/* Intermediación ponderada: igual que la anterior, pero el largo de cada enlace es 1/peso.
   Un enlace usado 10 veces es 10 veces más corto que uno usado una vez, así que los caminos
   mínimos pasan por las conexiones más repetidas. Brandes con Dijkstra. */
function intermediacionPonderada(N, enlaces, dirigida, avisar) {
  const { ini, v, id } = vecinos(N, enlaces, !dirigida), largo = Float64Array.from(id, e => 1 / enlaces[e][2]);
  const BE = new Float64Array(enlaces.length);
  const B = new Float64Array(N), D = new Float64Array(N), S = new Float64Array(N), dep = new Float64Array(N);
  const orden = new Int32Array(N), monton = new Int32Array(N), lugar = new Int32Array(N);
  const EPS = 1e-10;             // 1/3 + 1/3 + 1/3 debe empatar con 1
  let n = 0, reloj = Date.now();
  const subir = i => {
    const x = monton[i], d = D[x];
    while (i > 0) { const p = (i - 1) >> 1, y = monton[p]; if (D[y] <= d) break; monton[i] = y; lugar[y] = i; i = p; }
    monton[i] = x; lugar[x] = i;
  };
  const sacar = () => {
    const r = monton[0], x = monton[--n];
    if (n) {
      const d = D[x]; let i = 0;
      for (;;) {
        let c = 2 * i + 1;
        if (c >= n) break;
        if (c + 1 < n && D[monton[c + 1]] < D[monton[c]]) c++;
        if (D[monton[c]] >= d) break;
        monton[i] = monton[c]; lugar[monton[i]] = i; i = c;
      }
      monton[i] = x; lugar[x] = i;
    }
    return r;
  };
  for (let s = 0; s < N; s++) {
    D.fill(Infinity); S.fill(0); dep.fill(0);
    D[s] = 0; S[s] = 1; monton[0] = s; lugar[s] = 0; n = 1;
    let t = 0;
    while (n) {
      const a = sacar(), da = D[a];
      orden[t++] = a;
      for (let q = ini[a]; q < ini[a + 1]; q++) {
        const b = v[q], d = da + largo[q];
        if (d < D[b] - EPS) {
          if (D[b] === Infinity) { monton[n] = b; lugar[b] = n++; }
          D[b] = d; S[b] = S[a]; subir(lugar[b]);
        } else if (d <= D[b] + EPS) S[b] += S[a];
      }
    }
    for (let i = t - 1; i >= 0; i--) {
      const a = orden[i];
      for (let q = ini[a]; q < ini[a + 1]; q++) {
        const b = v[q];
        if (Math.abs(D[a] + largo[q] - D[b]) <= EPS) { const c = S[a] / S[b] * (1 + dep[b]); dep[a] += c; BE[id[q]] += c; }
      }
      if (a !== s) B[a] += dep[a];
    }
    if (avisar && Date.now() - reloj > 200) { reloj = Date.now(); avisar((s + 1) / N); }
  }
  const norma = N > 2 ? 1 / ((N - 1) * (N - 2)) : 0, normaE = N > 1 ? 1 / (N * (N - 1)) : 0;
  return { nodo: Array.from(B, x => x * norma), enlace: Array.from(BE, x => x * normaE) };
}

if (typeof module !== 'undefined') module.exports = { construir, metricas, intermediacion, intermediacionPonderada };
else onmessage = ({ data: { eventos, op } }) => {
  try {
    const red = construir(eventos, op);
    postMessage({ tipo: 'red', ...red, ...metricas(red, op.dirigida) });
    for (const [clave, f] of [['intermediacion', intermediacion], ['ponderada', intermediacionPonderada]]) {
      const valores = f(red.nodos.length, red.enlaces, op.dirigida, p => postMessage({ tipo: 'avance', clave, p }));
      postMessage({ tipo: 'valores', clave, valores: valores.nodo, enlace: valores.enlace });
    }
  } catch (e) {
    postMessage({ tipo: 'error', demasiados: e.message === 'demasiados', texto: e.message });
  }
};
