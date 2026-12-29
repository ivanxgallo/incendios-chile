/* Red de incendios: construye el grafo y calcula sus métricas.
   En la página corre en segundo plano (Web Worker), para no congelar el mapa.

   Nodos:   celdas de una grilla con al menos un incendio.
   Enlaces: pares de incendios que cumplen la regla elegida, del más antiguo al más reciente.
   Peso:    cuántas veces se repite el enlace entre las mismas dos celdas. */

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
  const N = nodos.length, pesos = new Map();
  let pares = 0;
  const unir = (i, j) => {
    if (++pares > MAX_PARES) throw new Error('demasiados');
    let a = celda[i], b = celda[j];
    if (a === b && !op.auto) return;
    if (!op.dirigida && a > b) [a, b] = [b, a];
    const k = a * N + b, p = pesos.get(k);
    if (!p && pesos.size >= MAX_ENLACES) throw new Error('demasiados');
    pesos.set(k, (p || 0) + 1);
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
        for (const i of cajas.get((f + df) + '_' + (c + dc)) || []) if (distancia(ev[i], e) <= km) unir(i, j);
      const k = f + '_' + c;
      cajas.has(k) ? cajas.get(k).push(j) : cajas.set(k, [j]);
    });
  } else {
    const limite = op.tipo === 'ambos' ? km : Infinity;
    let revisados = 0;
    for (let i = 0; i < ev.length; i++)
      for (let j = i + 1; j < ev.length && ev[j].t - ev[i].t <= horas; j++) {
        if (++revisados > 1e9) throw new Error('demasiados');
        if (limite === Infinity || distancia(ev[i], ev[j]) <= limite) unir(i, j);
      }
  }
  const enlaces = [...pesos].map(([k, p]) => [Math.floor(k / N), k % N, p]);
  return { nodos, enlaces };
}

// Listas de vecinos compactas, sin autoenlaces
function vecinos(N, enlaces, ambos) {
  const ini = new Int32Array(N + 1);
  for (const [a, b] of enlaces) if (a !== b) { ini[a + 1]++; if (ambos) ini[b + 1]++; }
  for (let i = 0; i < N; i++) ini[i + 1] += ini[i];
  const pos = ini.slice(), v = new Int32Array(ini[N]);
  for (const [a, b] of enlaces) if (a !== b) { v[pos[a]++] = b; if (ambos) v[pos[b]++] = a; }
  return { ini, v };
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
    nodo: { grado, entrada, salida, fuerza, clustering },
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

// Algoritmo de Brandes, sin pesos, normalizado entre 0 y 1
function intermediacion(N, enlaces, dirigida, avisar) {
  const { ini, v } = vecinos(N, enlaces, !dirigida), B = new Float64Array(N);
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
        if (D[b] === D[a] + 1) dep[a] += S[a] / S[b] * (1 + dep[b]);
      }
      if (a !== s) B[a] += dep[a];
    }
    if (avisar && Date.now() - reloj > 200) { reloj = Date.now(); avisar((s + 1) / N); }
  }
  const norma = N > 2 ? 1 / ((N - 1) * (N - 2)) : 0;
  return Array.from(B, x => x * norma);
}

/* Intermediación ponderada: igual que la anterior, pero el largo de cada enlace es 1/peso.
   Un enlace usado 10 veces es 10 veces más corto que uno usado una vez, así que los caminos
   mínimos pasan por las conexiones más repetidas. Brandes con Dijkstra. */
function intermediacionPonderada(N, enlaces, dirigida, avisar) {
  const ambos = !dirigida, ini = new Int32Array(N + 1);
  for (const [a, b] of enlaces) if (a !== b) { ini[a + 1]++; if (ambos) ini[b + 1]++; }
  for (let i = 0; i < N; i++) ini[i + 1] += ini[i];
  const pos = ini.slice(), v = new Int32Array(ini[N]), largo = new Float64Array(ini[N]);
  for (const [a, b, p] of enlaces) if (a !== b) {
    v[pos[a]] = b; largo[pos[a]++] = 1 / p;
    if (ambos) { v[pos[b]] = a; largo[pos[b]++] = 1 / p; }
  }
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
        if (Math.abs(D[a] + largo[q] - D[b]) <= EPS) dep[a] += S[a] / S[b] * (1 + dep[b]);
      }
      if (a !== s) B[a] += dep[a];
    }
    if (avisar && Date.now() - reloj > 200) { reloj = Date.now(); avisar((s + 1) / N); }
  }
  const norma = N > 2 ? 1 / ((N - 1) * (N - 2)) : 0;
  return Array.from(B, x => x * norma);
}

if (typeof module !== 'undefined') module.exports = { construir, metricas, intermediacion, intermediacionPonderada };
else onmessage = ({ data: { eventos, op } }) => {
  try {
    const red = construir(eventos, op);
    postMessage({ tipo: 'red', ...red, ...metricas(red, op.dirigida) });
    for (const [clave, f] of [['intermediacion', intermediacion], ['ponderada', intermediacionPonderada]]) {
      const valores = f(red.nodos.length, red.enlaces, op.dirigida, p => postMessage({ tipo: 'avance', clave, p }));
      postMessage({ tipo: 'valores', clave, valores });
    }
  } catch (e) {
    postMessage({ tipo: 'error', demasiados: e.message === 'demasiados', texto: e.message });
  }
};
