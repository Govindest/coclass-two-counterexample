"""Exact checks of the arbitrary-coclass extension models using only Python."""

from itertools import product


def model(prime, length, quotient_power, twist, trivial_block=False):
    """Build the carry multiplication for one Jordan block and an optional fixed line."""
    period = prime**quotient_power
    dimension = length + int(trivial_block)
    vectors = tuple(product(range(prime), repeat=dimension))
    zero = vectors[0]
    lift, identity = (zero, 1), (zero, 0)
    elements = tuple((vector, index) for vector in vectors for index in range(period))

    def action(vector):
        shifted = tuple((vector[i] + vector[i - 1]) % prime for i in range(1, length))
        return (vector[0],) + shifted + vector[length:]

    actions = [{vector: vector for vector in vectors}]
    for _ in range(1, period):
        actions.append({vector: action(image) for vector, image in actions[-1].items()})

    def multiply(left, right):
        vector, index = left
        other_vector, other_index = right
        carry, reduced_index = divmod(index + other_index, period)
        image = actions[index][other_vector]
        result = tuple((v + w + carry * u) % prime for v, w, u in zip(vector, image, twist))
        return result, reduced_index

    def power(element, exponent):
        result = identity
        while exponent:
            if exponent & 1:
                result = multiply(result, element)
            exponent //= 2
            element = multiply(element, element)
        return result

    def commute(left, right):
        return multiply(left, right) == multiply(right, left)

    return elements, lift, identity, multiply, power, commute


def assert_isomorphism(source, target, mapping):
    source_elements, _, _, source_mul, _, _ = source
    target_elements, _, _, target_mul, _, _ = target
    assert len(set(mapping.values())) == len(source_elements) == len(target_elements)
    assert set(mapping.values()) == set(target_elements)
    for left in source_elements:
        for right in source_elements:
            assert mapping[source_mul(left, right)] == target_mul(mapping[left], mapping[right])


def check_one_block(prime, length, quotient_power, twist_coefficient):
    period = prime**quotient_power
    twist = (0,) * (length - 1) + (twist_coefficient,)
    target = model(prime, length, quotient_power, twist)
    elements, lift, identity, multiply, power, commute = target
    vector_basis = tuple(
        (tuple(int(i == j) for i in range(length)), 0) for j in range(length)
    )
    frattini = tuple(x for x in elements if x[0][0] == 0 and x[1] % prime == 0)
    frattini_generators = (power(lift, prime),) + vector_basis[1:]
    frattini_center = tuple(
        x for x in frattini if all(commute(x, g) for g in frattini_generators)
    )
    centralizer = tuple(
        x for x in elements if all(commute(x, g) for g in frattini_center)
    )

    q = next(prime**j for j in range(1, quotient_power + 1) if prime**j >= length - 1)
    expected_centralizer = tuple(
        (v, k) for v, k in elements
        if not any(v[:max(0, length - q)]) and (length == 2 or k % prime == 0)
    )
    assert centralizer == expected_centralizer
    filter_holds = any(length == prime**h + 1 for h in range(1, quotient_power))
    assert (centralizer == frattini) == filter_holds

    generators = (lift, vector_basis[0])
    center = {x for x in elements if all(commute(x, g) for g in generators)}
    second_center = {
        x for x in elements
        if all(any(multiply(multiply(g, x), z) == multiply(x, g) for z in center)
               for g in generators)
    }
    threshold_is_power = any(length - 1 == prime**j for j in range(quotient_power + 1))
    assert len(second_center) == prime ** (1 + int(threshold_is_power)) * len(center)
    if filter_holds:
        omega_in_gamma3 = all(
            index == 0 and not any(vector[:2])
            for vector, index in second_center if power((vector, index), prime) == identity
        )
        assert omega_in_gamma3 == (twist_coefficient != 0 and length > 3)

    exponent = period if all(power(x, period) == identity for x in elements) else period * prime
    if length < period:
        assert exponent == period * prime**twist_coefficient
    else:
        assert length == period
        assert exponent == period * prime
        source = model(prime, length, quotient_power, (0,) * length)
        correcting_vector = ((-twist_coefficient % prime,) + (0,) * (length - 1), 0)
        corrected_lift = multiply(correcting_vector, lift)
        assert power(corrected_lift, period) == identity
        mapping = {
            (vector, index): multiply((vector, 0), power(corrected_lift, index))
            for vector, index in source[0]
        }
        assert_isomorphism(source, target, mapping)


def check_two_block_absorption(prime, length, quotient_power):
    target = model(prime, length, quotient_power, (0,) * length + (1,), trivial_block=True)
    source = model(prime, length, quotient_power + 1, (0,) * length)
    _, lift, _, multiply, power, _ = target
    mapping = {
        (vector, index): multiply((vector + (0,), 0), power(lift, index))
        for vector, index in source[0]
    }
    assert_isomorphism(source, target, mapping)


if __name__ == "__main__":
    one_block_parameters = (
        (2, 2, 1), (2, 2, 2), (2, 3, 2), (2, 4, 2), (2, 2, 3), (2, 3, 3),
        (2, 4, 3), (2, 5, 3), (3, 2, 1), (3, 3, 1), (3, 2, 2), (3, 3, 2), (3, 4, 2),
    )
    two_block_parameters = ((2, 2, 1), (2, 3, 2), (3, 2, 1))
    for parameters in one_block_parameters:
        for twist_coefficient in (0, 1):
            check_one_block(*parameters, twist_coefficient)
    for parameters in two_block_parameters:
        check_two_block_absorption(*parameters)
    print(f"Checked {2 * len(one_block_parameters)} one-block models "
          f"and {len(two_block_parameters)} two-block absorption isomorphisms.")
