{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TenthDetection where

private
  module TenthTower where
    -- A binary kernel identifies only elements with the same double.
    -- This excludes a lift of order two for the next kernel generator
    -- as soon as one lift with nonzero double is known.
    open import Cubical.Foundations.Prelude
    open import Cubical.Data.Sum.Base as Sum using (_⊎_; inl; inr)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Data.Fin.Base using (Fin)
    open import Cubical.Relation.Nullary using (¬_)
    import Cubical.Data.Empty as Empty
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Homotopy.Group.Base using (1π'; π'-comm)
    open import Cubical.HITs.Sn.Base using (S₊∙)
    open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer)
    open import Cubical.Algebra.Group.Properties using (module GroupTheory)
    open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
    open import StemSeven.TorsionTransfer using (Comm; module Torsion)
    open import StemThree.TwoPrimaryReadout using (multiply)
    open import TenthSuspensions using (A; E₉; E₁₀; E₁₁; from-nine; module Eleven)
    open import TenthKernels using (module K₉; module K₁₀)
    open import OctonionicSquare using (module Tenth)
    open Tenth using (double)
    import NineSquareEta as N
    import NullHopf as H
    import MarkedNullHopf as M

    open IsGroupHom
    private
      Cases : (B : Group₀) → fst B → fst B → Type₀
      Cases B u x = T.∥ (x ≡ GroupStr.1g (snd B)) ⊎ (x ≡ u) ∥₁

      from-bit : (B : Group₀) (u x : fst B) →
        T.∥ Σ[ i ∈ Fin 2 ] pos (fst i) ℤ[ B ]· u ≡ x ∥₁ → Cases B u x
      from-bit B u x = T.rec T.squash₁ λ { (i , t) →
        ℤ/2-elim {A = λ k → pos (fst k) ℤ[ B ]· u ≡ x → Cases B u x}
          (λ p → T.∣ inl (sym p) ∣₁) (λ p → T.∣ inr (sym p ∙ GroupStr.·IdR (snd B) u) ∣₁) i t }

    DoubleKernel : {B D : Group₀} → GroupHom B D → Type₀
    DoubleKernel {B} f = (x : fst B) → isInKer f x → pos 2 ℤ[ B ]· x ≡ GroupStr.1g (snd B)

    module BinaryLift {B D : Group₀} (c : Comm B) (f : GroupHom B D) (kernel : DoubleKernel f) where
      private
        module B = GroupStr (snd B)
        module D = GroupStr (snd D)
        two = Torsion.scale B c 2

      abstract
        agree : (x y : fst B) → fst f x ≡ fst f y → fst two x ≡ fst two y
        agree x y e = GroupTheory.·CancelR B (B.inv (fst two y))
          (cong (fst two x B.·_) (sym (presinv (snd two) y))
            ∙ sym (pres· (snd two) x (B.inv y))
            ∙ kernel _ (pres· (snd f) x (B.inv y) ∙ cong₂ D._·_ e (presinv (snd f) y) ∙ D.·InvR _)
            ∙ sym (B.·InvR _))

        reflect : (y : fst B) → ¬ (fst two y ≡ B.1g) →
          (x : fst B) → fst two x ≡ B.1g → Cases D (fst f y) (fst f x) → isInKer f x
        reflect y nz x p = T.rec (D.is-set _ _) (Sum.rec (λ r → r)
          (λ r → Empty.rec (nz (sym (agree x y r) ∙ p))))

    private
      nine : (x : fst (A 9)) → isInKer E₉ x → Cases (A 9) K₉.u x
      nine x r = from-bit (A 9) K₉.u x (transport (K₉.kernel x) r)

      ten : (x : fst (A 10)) → isInKer E₁₀ x → Cases (A 10) K₁₀.u x
      ten x r = from-bit (A 10) K₁₀.u x (transport (K₁₀.kernel x) r)

      module L₉ = BinaryLift (π'-comm 17 {A = S₊∙ 9}) E₉ (H.Binary.twice E₉ K₉.u K₉.period nine)
      module L₁₀ = BinaryLift (π'-comm 18 {A = S₊∙ 10}) E₁₀ (H.Binary.twice E₁₀ K₁₀.u K₁₀.period ten)

      abstract
        obstruction-two : pos 2 ℤ[ A 7 ]· N.obstruction ≡ 1π' 17
        obstruction-two = sym (multiply (A 7) Tenth.X.bottom 2 12)
          ∙ snd (Tenth.X.necessary 24 (cong (pos 24 ℤ[ A 8 ]·_) (sym TenthKernels.mark-eight)
            ∙ TenthKernels.K₈.period))

        first-kernel : (x : fst (A 7)) → isInKer double x → Cases (A 7) N.obstruction x
        first-kernel x p = transport (N.kernel x) p

      module L₇ = BinaryLift (π'-comm 15 {A = S₊∙ 7}) double
        (H.Binary.twice double N.obstruction obstruction-two first-kernel)

    module With (nz : ¬ (N.obstruction ≡ 1π' 17)) where
      abstract
        extra : ¬ (Tenth.aη ≡ 1π' 17)
        extra p = nz (transport (sym N.obstruction-zero) p)

        twelve : ¬ (pos 12 ℤ[ A 9 ]· H.s₉ ≡ 1π' 19)
        twelve = H.from-extra extra

      module W = M.Whitehead.Exact twelve
      private
        u₉ = pos 6 ℤ[ A 9 ]· H.s₉
        u₁₀ = pos 3 ℤ[ A 10 ]· H.s₁₀

        abstract
          down-ten : (x : fst (A 10)) → pos 2 ℤ[ A 10 ]· x ≡ 1π' 20 →
            isInKer E₁₁ (fst E₁₀ x) → isInKer E₁₀ x
          down-ten x p r = L₁₀.reflect u₁₀ (λ q → W.survives (multiply (A 10) H.s₁₀ 2 3 ∙ q))
            x p (subst (λ z → Cases (A 11) z (fst E₁₀ x))
              (sym W.eleven ∙ sym (homPresℤ· E₁₀ H.s₁₀ (pos 3))) T.∣ Eleven.kernel _ r ∣₁)

          down-nine : (x : fst (A 9)) → pos 2 ℤ[ A 9 ]· x ≡ 1π' 19 →
            isInKer E₁₀ (fst E₉ x) → isInKer E₉ x
          down-nine x p r = L₉.reflect u₉ (λ q → twelve (multiply (A 9) H.s₉ 2 6 ∙ q))
            x p (subst (λ z → Cases (A 10) z (fst E₉ x))
              (sym W.ten ∙ sym (homPresℤ· E₉ H.s₉ (pos 6))) (ten _ r))

      abstract
        -- Stabilizing a class killed by two costs only the first kernel.
        reflect : (x : fst (A 7)) → pos 2 ℤ[ A 7 ]· x ≡ 1π' 17 →
          isInKer from-nine (fst double x) → isInKer double x
        reflect x p r = L₇.reflect N.six (λ q → nz (multiply (A 7) Tenth.X.bottom 2 6 ∙ q))
          x p (subst (λ z → Cases (A 9) z y) (sym W.nine ∙ H.twelve)
            (nine y (down-nine y t (down-ten (fst E₉ y)
              (sym (homPresℤ· E₉ y (pos 2)) ∙ cong (fst E₉) t ∙ pres1 (snd E₉)) r))))
          where
          y : fst (A 9)
          y = fst double x
          t : pos 2 ℤ[ A 9 ]· y ≡ 1π' 19
          t = sym (homPresℤ· double x (pos 2)) ∙ cong (fst double) p ∙ pres1 (snd double)

-- The two axes of π₁₂(S³) separate the unstable and stable tests.
-- The first generates the entire double-suspension kernel at seven.
-- The second survives to the stable group and represents μη.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Sum.Base as Sum using (_⊎_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemThree.FiniteFamilyBound using (Bound)
open import SuspensionComposition using (module Post)
open import TenthSuspensions using (A; from-nine)
open import OctonionicSquare using (module Tenth)
open Tenth using (double)
open import SeventhDetection using (lifted; module On; first; two)
open import MuClassification using (Candidate; exists)
import NineGeometricKernel as K
import NineClassification as Nine
import NineSquareEta as N
import BottomNine
import EtaShift
import MarkedNullHopf as M
import TenthMarks as Marks
import NullHopf as H
import TenthStem

abstract
  first-axis : fst lifted K.b ≡ N.obstruction
  first-axis = T.rec (S.squash₂ _ _) (Sum.rec (λ r → Empty.rec (first r)) (λ r → r))
    (transport (N.kernel (fst lifted K.b)) BottomNine.zero)

  obstruction : ¬ (N.obstruction ≡ 1π' 17)
  obstruction p = first (first-axis ∙ p)

module Tower = TenthTower.With obstruction
open Tower public using (twelve; extra; reflect)
module Whitehead = Tower.W
module AtNine = TenthStem.AtNine twelve

abstract
  -- In particular both Whitehead kernel generators are nonzero.
  upper : Bound 6 (fst (A 12))
  upper = AtNine.upper

  second-axis : (c : Candidate) →
    fst from-nine (fst double (fst lifted (On.m c))) ≡ Marks.μη
  second-axis c = Post.natural 11 2 1 HopfMap 10 (On.m c)
    ∙ EtaShift.commutes (Nine.μ c) ∙ sym (M.Eta.computes c)

  survives : (c : Candidate) → ¬ (fst double (fst lifted (On.m c)) ≡ 1π' 19)
  survives c p = T.rec Empty.isProp⊥
    (Sum.rec (On.second c) (λ r → On.distinct c (r ∙ sym first-axis)))
    (transport (N.kernel (fst lifted (On.m c))) p)

  mu-eta : ¬ (Marks.μη ≡ 1π' 22)
  mu-eta r = T.rec Empty.isProp⊥ (λ c → survives c
    (reflect (fst lifted (On.m c)) (two (On.m c)) (second-axis c ∙ r))) exists

-- Combine the 2-primary calculation with detection at 3.
module Detected (nz : ¬ (Marks.β₁ ≡ 1π' 22)) = AtNine.Detected mu-eta nz
