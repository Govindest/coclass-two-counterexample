"""Reconstruct one order-729 countermodel using independent full matrix products."""

from itertools import product


P = 3
SIZE = 5
ID = tuple(int(i == j) for i, j in product(range(SIZE), repeat=2))


def decode(number):
    matrix = list(ID)
    for i in range(SIZE):
        for j in range(i + 1, SIZE):
            number, matrix[SIZE * i + j] = divmod(number, P)
    assert number == 0
    return tuple(matrix)


def multiply(a, b):
    return tuple(
        sum(a[SIZE * i + k] * b[SIZE * k + j] for k in range(i, j + 1)) % P
        for i, j in product(range(SIZE), repeat=2)
    )


def power(a, n):
    value = ID
    for _ in range(n):
        value = multiply(value, a)
    return value


def comm(a, b):
    return multiply(power(multiply(b, a), 8), multiply(a, b))


def generate(*basis):
    seen = {ID}
    pending = [ID]
    for a in pending:
        for b in basis:
            c = multiply(a, b)
            if c not in seen:
                seen.add(c)
                pending.append(c)
    return seen


def sparsify(elements):
    basis = []
    included = {ID}
    for a in sorted(elements):
        if a not in included:
            basis.append(a)
            included = generate(*basis)
    assert included == set(elements)
    return basis


def comm_subgroup(inner_basis, group_basis):
    basis = [comm(a, b) for a, b in product(inner_basis, group_basis)]
    current = generate(*basis)
    while True:
        conjugates = [multiply(power(g, 8), multiply(a, g)) for a, g in product(basis, group_basis)]
        augmented = generate(*(basis + conjugates))
        if augmented == current:
            return current
        basis = sparsify(augmented)
        current = augmented


def show(a):
    return ' '.join(f'{i+1}{j+1}:{a[i*SIZE+j]}' for i in range(SIZE) for j in range(i+1, SIZE) if a[i*SIZE+j]) or 'I'


def main():
    a, b, omega_witness = (decode(x) for x in (21951, 1, 729))
    basis = [a, b]
    group = generate(*basis)
    assert len(group) == 3**6
    lower = [group]
    for _ in range(4):
        lower.append(comm_subgroup(sparsify(lower[-1]), basis))
    assert lower[-1] == {ID} and len(lower[-2]) > 1
    assert comm_subgroup(basis, basis) == lower[1]
    power_set = {power(g, 3) for g in group}
    cube_subgroup = generate(*power_set)
    assert lower[1] - cube_subgroup
    assert all(power(g, 3) == ID for g in lower[1])
    assert multiply(power(a, 3), power(b, 3)) != power(multiply(a, b), 3)
    phi = generate(*sparsify(lower[1]), *sparsify(cube_subgroup))
    assert len(group) == 9 * len(phi)
    phi_basis = sparsify(phi)
    phi_center = {g for g in phi if all(comm(g, x) == ID for x in phi_basis)}
    centralizer = {g for g in group if all(comm(g, x) == ID for x in sparsify(phi_center))}
    assert centralizer == phi
    upper = [{ID}]
    for _ in range(4):
        upper.append({g for g in group if all(comm(g, x) in upper[-1] for x in basis)})
    assert upper[-1] == group and upper[-2] != group
    center, z2, z3 = upper[1:4]
    assert len(z2) == 9 * len(center)
    assert all(power(g, 3) in center for g in z2)
    assert omega_witness in z2 and power(omega_witness, 3) == ID and omega_witness not in lower[2]
    print('generators:', show(a), '/', show(b))
    print('order-three witness:', show(omega_witness))
    print('Hall obstruction cubes:', show(multiply(power(a, 3), power(b, 3))), '/', show(power(multiply(a, b), 3)))
    print('order/lower-central:', [len(x) for x in lower])
    print('upper-central:', [len(x) for x in upper])
    print('cubes/Frattini/Frattini-center/centralizer:', *(len(x) for x in (cube_subgroup, phi, phi_center, centralizer)))
    print('Frattini equals Z3:', phi == z3)
    print('basis details:')
    for name, subgroup in [('G³', cube_subgroup), ('derived', lower[1]), ('gamma3', lower[2]),
                           ('gamma4', lower[3]), ('Phi', phi), ('Z(Phi)', phi_center), ('Z', center), ('Z2', z2)]:
        print(name, [show(x) for x in sparsify(subgroup)])


if __name__ == '__main__':
    main()
