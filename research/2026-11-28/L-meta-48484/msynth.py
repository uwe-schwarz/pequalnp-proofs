import itertools

def encode(n, rows, r, prefix=()):
    # rows: list of (inputmask, wanted bit); prefix: fixed gates [("and"|"or", j, k)] placed first
    nv = [0]; cl = []
    def new(): nv[0] += 1; return nv[0]
    W = n + r; R = len(rows)
    X = {(i, t): new() for i in range(n, W) for t in range(R)}
    isO = {i: new() for i in range(n, W)}
    S1 = {(i, j): new() for i in range(n, W) for j in range(i)}
    S2 = {(i, k): new() for i in range(n, W) for k in range(i)}
    for i in range(n, W):
        for S, lo in ((S1, 0), (S2, 1)):
            vs = [S[i, j] for j in range(i)]
            cl.append(vs)
            for a, b in itertools.combinations(vs, 2): cl.append([-a, -b])
        for j in range(i):
            for k in range(j + 1): cl.append([-S1[i, j], -S2[i, k]])
        for t, (inp, want) in enumerate(rows):
            xi = X[i, t]
            for j in range(i):
                if j < n:
                    bit = (inp >> j) & 1
                    for S in (S1, S2):
                        if bit == 0: cl.append([isO[i], -S[i, j], -xi])       # AND with a false input
                        else: cl.append([-isO[i], -S[i, j], xi])              # OR with a true input
                else:
                    vj = X[j, t]
                    for S in (S1, S2):
                        cl.append([isO[i], -S[i, j], vj, -xi]); cl.append([-isO[i], -S[i, j], -vj, xi])
            for j in range(i):
                for k in range(j + 1, i):
                    c1 = [isO[i], -S1[i, j], -S2[i, k], xi]; ok1 = True     # AND both true -> true
                    c2 = [-isO[i], -S1[i, j], -S2[i, k], -xi]; ok2 = True   # OR both false -> false
                    for w in (j, k):
                        if w < n:
                            bit = (inp >> w) & 1
                            if bit == 0: ok1 = False
                            else: ok2 = False
                        else:
                            c1.append(-X[w, t]); c2.append(X[w, t])
                    if ok1: cl.append(c1)
                    if ok2: cl.append(c2)
    for t, (inp, want) in enumerate(rows): cl.append([X[W - 1, t] if want else -X[W - 1, t]])
    for j in range(n, W - 1):   # every gate is used later
        cl.append([S1[i, j] for i in range(j + 1, W)] + [S2[i, j] for i in range(j + 1, W)])
    for g, (op, j, k) in enumerate(prefix):
        i = n + g; cl.append([isO[i]] if op == "or" else [-isO[i]]); cl.append([S1[i, min(j, k)]]); cl.append([S2[i, max(j, k)]])
    return nv[0], cl, dict(isO=isO, S1=S1, S2=S2)

def evalfull(n, gates, t):
    w = [(t >> j) & 1 for j in range(n)]
    for op, a, b in gates: w.append((w[a] | w[b]) if op == "or" else (w[a] & w[b]))
    return w[-1]
