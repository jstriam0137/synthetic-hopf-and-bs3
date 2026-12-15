{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MuReadout where

-- The value of the Moore bracket in the quotient by decomposables,
-- represented by a map on Cη₁₇. This requires no choice of a candidate.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.Exact using (im∈ker; ker∈im)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import SpectrumCharts using (G)
open import NineSpectrumCone using (test; bottom; at-nine; at-cone; multiply; vanishes; Factors)
open import MuCoset public using (Candidate; class; exists; twice; difference; translate)
import LowProducts as P
import Puppe

private
  module L = Puppe.Loops (S₊∙ 11)
  module C = L.Sequence (P.η 14)
  Z = G 9 0
  module A = GroupStr (snd Z)
  open IsGroupHom

W = L.H C.C.Cofiber
private module B = GroupStr (snd W)

abstract
  independent : (c d : Candidate) → fst test (class c) ≡ fst test (class d)
  independent c d = T.rec (B.is-set _ _) (λ { (v , e) →
    sym (cong (fst test) e ∙ pres· (snd test) (class c) (fst multiply v)
      ∙ cong (fst test (class c) B.·_) (vanishes _ (v , refl)) ∙ B.·IdR _) })
    (difference c d)

μ-bar : fst W
μ-bar = T.rec→Set B.is-set (λ c → fst test (class c)) independent exists

Represents : fst Z → Type₀
Represents x = T.∥ Σ[ c ∈ Candidate ] class c ≡ x ∥₁

abstract
  computes : (c : Candidate) → μ-bar ≡ fst test (class c)
  computes c = cong (T.rec→Set B.is-set (λ d → fst test (class d)) independent)
    (T.squash₁ exists T.∣ c ∣₁)

  on-bottom : isInKer bottom μ-bar
  on-bottom = im∈ker (at-cone _) (T.map (λ c → class c , sym (computes c)) exists)

  period : pos 2 ℤ[ W ]· μ-bar ≡ B.1g
  period = T.rec (B.is-set _ _) (λ c → cong (pos 2 ℤ[ W ]·_) (computes c)
    ∙ sym (homPresℤ· test (class c) (pos 2)) ∙ cong (fst test) (twice c)
    ∙ pres1 (snd test)) exists

  forward : (x : fst Z) → Represents x → fst test x ≡ μ-bar
  forward x = T.rec (B.is-set _ _) λ { (c , p) → cong (fst test) (sym p) ∙ sym (computes c) }

  -- Every element of this fibre comes from actual bracket choices.
  backward : (x : fst Z) → fst test x ≡ μ-bar → Represents x
  backward x h = T.rec T.squash₁ (λ c → T.rec T.squash₁
    (λ { (y , p) → T.map (λ { (d , q) → d , q ∙ cong (class c A.·_) p
      ∙ A.·Assoc _ _ _ ∙ cong (A._· x) (A.·InvR _) ∙ A.·IdL _ }) (translate c y) })
    (ker∈im (at-nine (A.inv (class c) A.· x))
      (pres· (snd test) _ _ ∙ cong₂ B._·_ (presinv (snd test) _)
        (h ∙ computes c) ∙ B.·InvL _))) exists

  detects : ¬ (μ-bar ≡ B.1g) → (c : Candidate) → ¬ Factors (class c)
  detects nz c p = nz (computes c ∙ vanishes _ p)

  zero-implies-member : μ-bar ≡ B.1g → Represents A.1g
  zero-implies-member e = backward A.1g (pres1 (snd test) ∙ sym e)
