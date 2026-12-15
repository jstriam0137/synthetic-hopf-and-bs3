{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineJamesRange where

-- A homomorphism from a group of exponent dividing 2ⁿ to C₃₀
-- lands in the unique subgroup of order two.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Data.Nat using (ℕ; zero; suc; _·_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (Fin; fzero; fone)
open import Cubical.Data.Sum.Base using (inl; inr)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; GroupHom; IsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import LoopDetection using () renaming (Killed to Exponent)
open import StemSeven.TorsionTransfer using (Comm; module Torsion; Inverse; inverse; compose; two)
open import StemThree.FiniteFamilyBound using (ImageBound)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StableStems.TwoValues using (module Pair)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)

pow2 : ℕ → ℕ
pow2 zero = 1
pow2 (suc n) = 2 · pow2 n

module Target (A U : Group₀) (c : Comm U) (chart : GroupEquiv (ℤGroup/ 30) U)
  (H : GroupHom A U) (n : ℕ) (kill : Exponent (pow2 n) A) where
  open IsGroupHom
  module M = GroupStr (snd U)
  module C = Chart 29 U chart
  target : fst U
  target = pos 15 ℤ[ U ]· C.generator
  module P = Pair U target (sym (multiply U C.generator 2 15) ∙ C.period C.generator)
  scale = Torsion.scale U c 15

  -- A power of two acts invertibly on classes annihilated by 15.
  invert : (r : ℕ) → Inverse 15 (pow2 r)
  invert zero = inverse 15 1 1 0 refl
  invert (suc r) = compose {m = 2} {n = pow2 r} (two 7) (invert r)

  labels : Fin 2 → fst U
  labels (0 , _) = M.1g
  labels _ = target

  cover : (z : fst U) → Σ[ l ∈ Fin 2 ] labels l ≡ fst scale z
  cover z with P.times (fst (invEq (fst chart) z))
  ... | inl a = fzero , sym a ∙ sym (homPresℤ· scale C.generator (pos (fst (invEq (fst chart) z))))
    ∙ cong (fst scale) (C.generates z)
  ... | inr b = fone , sym b ∙ sym (homPresℤ· scale C.generator (pos (fst (invEq (fst chart) z))))
    ∙ cong (fst scale) (C.generates z)

  abstract
    -- The target C₃₀ contributes its order-two component only.
    image-two : (x : fst A) → pos 2 ℤ[ U ]· fst H x ≡ M.1g
    image-two x = sym (snd (invert n) U y e)
      ∙ cong (pos (fst (invert n)) ℤ[ U ]·_) k ∙ rUnitℤ· U (pos (fst (invert n)))
      where
      y : fst U
      y = pos 2 ℤ[ U ]· fst H x
      e : pos 15 ℤ[ U ]· y ≡ M.1g
      e = sym (multiply U (fst H x) 15 2) ∙ C.period (fst H x)
      k : pos (pow2 n) ℤ[ U ]· y ≡ M.1g
      k = cong (pos (pow2 n) ℤ[ U ]·_) (sym (homPresℤ· H x (pos 2)))
        ∙ sym (homPresℤ· H (pos 2 ℤ[ A ]· x) (pos (pow2 n)))
        ∙ cong (fst H) (kill _) ∙ pres1 (snd H)

    image : ImageBound 2 (fst H)
    image l f = T.∣ (λ i → fst (cover (fst H (f i)))) ,
      (λ i j' e → sym (equal (f i)) ∙ cong labels e ∙ equal (f j')) ∣₁
      where
      equal : (x : fst A) → labels (fst (cover (fst H x))) ≡ fst H x
      equal x = snd (cover (fst H x)) ∙ cong (fst H x M.·_)
        (multiply U (fst H x) 7 2 ∙ cong (pos 7 ℤ[ U ]·_) (image-two x) ∙ rUnitℤ· U (pos 7))
        ∙ M.·IdR _
