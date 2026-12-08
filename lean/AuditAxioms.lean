import HappyEndingChirotope
import HappyEndingCerts

open HappyEndingChirotope
open HappyEndingCerts

-- Universal Chirotope, Signotope, and Binomial Theorems (20 theorems)
#print axioms det3_expand
#print axioms det3_swap12
#print axioms det3_swap23
#print axioms det3_cycle
#print axioms det3_translate
#print axioms det3_x_shear
#print axioms plucker_unit_id
#print axioms plucker_left_x_id
#print axioms plucker_right_x_id
#print axioms plucker_mid_x_id
#print axioms cup_left_mono
#print axioms cap_left_mono
#print axioms cup_right_mono
#print axioms cap_right_mono
#print axioms realizable_satisfies_packet
#print axioms det3_cup_trans
#print axioms det3_cap_trans
#print axioms packet_even_iff_convex4
#print axioms packet_not_even_iff_interior4
#print axioms packet_even_or_interior4
#print axioms binom_pascal
#print axioms binom_eq_zero_of_lt
#print axioms binom_le_pow2
#print axioms erdos_szekeres_lower_sum
#print axioms erdos_szekeres_upper_le_pow2

-- Kernel `decide` Certificates (16 theorems: C_Lean_01..C_Lean_16)
#print axioms cert01_plucker_syzygy_concrete
#print axioms cert02_packet_count_8_and_4_even
#print axioms cert03_shear_preserves_sample_triangle
#print axioms cert04_es4_lower_len_4
#print axioms cert05_es4_lower_general_position
#print axioms cert06_es4_lower_no_convex4
#print axioms cert07_es5_lower_len_8
#print axioms cert08_es5_lower_general_position
#print axioms cert09_es5_lower_no_convex5
#print axioms cert10_es6_lower_len_16
#print axioms cert11_es6_lower_general_position
#print axioms cert12_es6_lower_no_convex6
#print axioms cert13_cup_cap_T34_witness
#print axioms cert14_cup_cap_T44_witness
#print axioms cert15_es4_upper_all_1024_signotopes_force_convex4
#print axioms cert16_es_bounds_and_gaps_n3_to_n8
