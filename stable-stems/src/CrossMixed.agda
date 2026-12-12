{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=120 #-}
module CrossMixed where

-- Polarize the two inputs of the double by taking a : x = p,
-- b : p = y, c : p = p and d : x = y. The middle parameter is a
-- loop at p. The two outputs have types x = p and p = y.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (Pointed; _≃∙_)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.HITs.Sn using (S₊)
import Cubical.HITs.Join as J
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.JoinDiamond as Di
import SyntheticGeometry.BS3.CayleyDickson as CD
import SyntheticGeometry.BS3.LoopMultiplication as L
open import CrossLow using (Q∙; Q)
import CrossLaws

module On {ℓ : Level} (P : Pointed ℓ) (e : Q∙ ≃∙ Ω P) where
  open CrossLaws.On P e public
  module Double = CD.Double (S₊ 2) Imag.imaginaries
    (λ x y z → sym (L.associator P Q∙ e x y z))

  module At {x y : T} (r : Data x y) where
    u = fst r
    v = fst (snd r)
    l = fst (snd (snd r))
    t = fst (snd (snd (snd r)))
    D = fst (snd (snd (snd (snd r))))
    n = fst (snd (snd (snd (snd (snd r)))))
    m = snd (snd (snd (snd (snd (snd r)))))
    H = marked
    F = A l
    G = A t
    F' = R l
    G' = R t
    XX = fst u
    YY = fst v

    ac : U F → Q → U F
    ac = mul F H F
    ad : U F → U D → U G
    ad a = mul F' D G (inv l a)
    cb : Q → U G → U G
    cb = mul H G G
    db : U D → U G → U F
    db d b = mul D G' F (fst (m d)) (inv t b)

    Cancel : U F → Q → Type₀
    Cancel a c = mul F F' XX (ac a c) (inv l (ac a c)) ≡ val u
    Move : U D → U G → Type₀
    Move d b = db d b ≡ fst (n (mul D G' F d (inv t b)))

    cancel : (a : U F) (c : Q) → Cancel a c
    cancel a c = inverse-right l u (ac a c)
    move : (d : U D) (b : U G) → Move d b
    move d b = cong (λ z → mul D G' F z (inv t b)) (snd (m d))
      ∙ sym (snd (n (mul D G' F d (inv t b))))

    module AtFour (a : U F) (b : U G) (c : Q) (d : U D)
      (close : Cancel a c) (shift : Move d b) where
      ca = mul H F' F' (Imag.conjugate c) (inv l a)
      cad = mul F' D G ca d
      s = mul G G' H cad (inv t b)
      f : Q → U F
      f z = ac a (X c (Imag.negative z))
      g : Q → U G
      g z = cb c (cb z b)
      first : f S.south ≡ ac a c
      first = cong (ac a) (right H center c)
      third : g S.north ≡ cb c b
      third = cong (cb c) (left center G b)

      cancellation : ac a (X c s) ≡ mul D G' F d (inv t b)
      cancellation = sym (rebracket F H H F H F a c s)
        ∙ sym (rebracket F G G' D H F (ac a c) cad (inv t b))
        ∙ cong (λ z → mul D G' F z (inv t b)) (sym (rebracket F F' D XX G D (ac a c) ca d))
        ∙ cong (λ z → mul D G' F (mul XX D D z d) (inv t b))
          (cong (mul F F' XX (ac a c)) (sym (flip l a c)) ∙ close)
        ∙ cong (λ z → mul D G' F z (inv t b)) (left u D d)

      second : f s ≡ db d b
      second = cong (ac a) (factor H sign c s) ∙ factor F n a (X c s)
        ∙ cong (λ z → fst (n z)) cancellation ∙ sym shift

      fourth : g s ≡ ad a d
      fourth = cong (cb c)
        (rebracket G G' G H YY G cad (inv t b) b
          ∙ cong (mul G YY G cad) (inverse-left t v b)
          ∙ right G v cad)
        ∙ sym (rebracket H F' D F' G G c ca d)
        ∙ cong (λ z → mul F' D G z d) (sym (rebracket H H F' H F' F' c (Imag.conjugate c) (inv l a)))
        ∙ cong (λ z → mul F' D G (mul H F' F' z (inv l a)) d) (Double.inverse-right c)
        ∙ cong (λ z → mul F' D G z d) (left center F' (inv l a))

      diamond : Di.Shape.Diamond (U F) (U G) (ac a c) (db d b) (cb c b) (ad a d)
      diamond = transport
        (λ i → Di.Shape.Diamond (U F) (U G) (first i) (second i) (third i) (fourth i))
        (Di.Image.diamond f g S.south s S.north s (Di.Suspension.diamond (S₊ 2) s))

      square : Square (J.push (ac a c) (ad a d)) (sym (J.push (db d b) (cb c b)))
        (J.push (ac a c) (cb c b)) (sym (J.push (db d b) (ad a d)))
      square = Di.Shape.square (U F) (U G) _ _ _ _ diamond

    AB = J.join (U F) (U G)
    CDomain = J.join Q (U D)

    multiply : AB → CDomain → AB
    multiply (J.inl a) (J.inl c) = J.inl (ac a c)
    multiply (J.inl a) (J.inr d) = J.inr (ad a d)
    multiply (J.inr b) (J.inl c) = J.inr (cb c b)
    multiply (J.inr b) (J.inr d) = J.inl (db d b)
    multiply (J.inl a) (J.push c d j) = J.push (ac a c) (ad a d) j
    multiply (J.inr b) (J.push c d j) = J.push (db d b) (cb c b) (~ j)
    multiply (J.push a b i) (J.inl c) = J.push (ac a c) (cb c b) i
    multiply (J.push a b i) (J.inr d) = J.push (db d b) (ad a d) (~ i)
    multiply (J.push a b i) (J.push c d j) = AtFour.square a b c d (cancel a c) (move d b) i j
