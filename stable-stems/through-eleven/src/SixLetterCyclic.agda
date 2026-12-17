{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixLetterCyclic where

-- The degree-18 source consists entirely of mixed terms. A single
-- coefficient therefore controls the kernel in degree 17.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Functions.Embedding using (isEmbedding)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (north; south; merid)
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Homotopy.Connected using (isConnectedPath; isConnectedSubtr)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (Iso-EM-ΩEM+1)
open import Cubical.ZCohomology.Base using (coHomK-ptd)
open import CohomologyCoordinates using (Coordinates; realize; transport-coordinates; module With)
open import DividedCoordinates using (cup)
open import FiveColumns using (module Summands)
open import SevenRestriction using (U; V; encode; u; module Extend; module Domain)
import JamesWordClasses
open JamesWordClasses.At 4 using (linear; quadratic; cubic)
import SevenRestriction as R
import SixLetterExtension as M
import TripleEM
import SevenColumns
import Cubical.Homotopy.EilenbergMacLane.GroupStructure
open import Cubical.ZCohomology.GroupStructure using (_+ₖ_)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣_; _⌣ₖ_)
import WordClasses
import CoefficientShift as Shift
import OddJames as O
import SuspensionColumns as Columns

open import Cubical.HITs.Susp using (toSusp)
open import FibreCohomology using (pull)
open import CyclicSections using (Kills; Equalized)
open import Cubical.Algebra.AbGroup.Base using (AbGroupHom)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (inducedFun-EM)
import Cubical.HITs.PropositionalTruncation as T
import CyclicCoordinate
import CyclicColumns

module Lower (h : Ω (S₊∙ 7) →∙ Ω (S₊∙ 13))
  (p : S.∣ u ∘ fst h ∣₂ ≡ S.∣ quadratic ∘ fst encode ∣₂)
  (A : AbGroup ℓ-zero) where
  private
    module N = R.On A
    module C = Columns.For.On (S₊∙ 6) V
      (isConnectedSubtr 3 10 (isConnectedPath 13 (sphereConnected 13) _ _)) (fst h) A
    module I = C.Initial 10 (isConnectedσ 5 {A = S₊∙ 6} (sphereConnected 6))
      (isConnectedSubtr 12 1 (isConnectedPath 13 (sphereConnected 13) _ _))
    module D = Domain.On A

    off : (n : ℕ) → isContr (N.H (6 + n)) → isContr (N.H n)
      → isContr (D.H (6 + n)) → isEquiv (C.column (6 + n))
    off n a b = C.vanishing (6 + n) a (subst (λ Z → isContr S.∥ (V → Z) ∥₂)
      (sym (O.On.sphere A 6 n)) b)

    abstract
      first : C.Below 11
      first = I.through , off 5 (N.away 0 10 0 refl) (N.away 0 4 6 refl) (D.away 1 4 0 refl)

  abstract
    below : C.Below 17
    below = ((((((first , SevenColumns.On.twelve h p A) ,
      off 7 (N.away 1 0 10 refl) (N.away 0 6 4 refl) (D.away 2 0 4 refl)) ,
      off 8 (N.away 1 1 9 refl) (N.away 0 7 3 refl) (D.away 2 1 3 refl)) ,
      off 9 (N.away 1 2 8 refl) (N.away 0 8 2 refl) (D.away 2 2 2 refl)) ,
      off 10 (N.away 1 3 7 refl) (N.away 0 9 1 refl) (D.away 2 3 1 refl)) ,
      off 11 (N.away 1 4 6 refl) (N.away 0 10 0 refl) (D.away 2 4 0 refl))

module On (h : Ω (S₊∙ 7) →∙ Ω (S₊∙ 13))
  (p : S.∣ u ∘ fst h ∣₂ ≡ S.∣ quadratic ∘ fst encode ∣₂)
  (A : AbGroup ℓ-zero) (I : Type₀) (B : I → AbGroup ℓ-zero)
  (q : (i : I) → AbGroupHom A (B i)) (all : (x y : fst A) → Equalized (λ i → fst (q i)) x y) where
  private
    module N = R.On A
    module E = M.On A
    module Q = Summands V (S₊∙ 6) A 18
    module J = CyclicColumns.For.At (S₊∙ 6) V
      (isConnectedSubtr 3 10 (isConnectedPath 13 (sphereConnected 13) _ _)) (fst h) A I B q 16

    mixed : (coHomK-ptd 18 →∙ EM∙ A 18) ≃ S.∥ (V → S₊ 6 → EM A 18) ∥₂
    mixed = compEquiv (Shift.On.shift 6 10 A g , Shift.On.shifts 6 10 A g)
      (compEquiv (realize 12 u (S₊∙ 6 →∙ EM∙ A 18 ∙) ,
        subst (Coordinates 12 u) (sym (With.sphere A 6 12)) N.twelve)
        (S.map Q.forget , Q.mixed (N.away 1 5 5 refl)))
      where
      g = cup 6 12

    input = S.∥ (V → S₊ 6 → EM A 18) ∥₂
    read : (i : I) → (typ (coHomK-ptd 18) → EM (B i) 18) → S.∥ (V → S₊ 6 → EM (B i) 18) ∥₂
    read i f = S.∣ (λ v x → f (fst (fst (fst (cup 6 12)) (u v)) x)) ∣₂

    abstract
      same : (x y : input) → Equalized (λ i → S.map (J.transform i)) x y
      same x y = T.map (λ { (i , e) → i ,
        (cong (S.map (J.transform i)) (sym (secEq mixed x)) ∙ cong (read i) e
          ∙ cong (S.map (J.transform i)) (secEq mixed y)) })
        (CyclicCoordinate.On.equalize A I B q all 17 (invEq mixed x) (invEq mixed y))

      kernel : Kills (Extend.compare A 18 (fst h)) J.transform
      kernel f g r = T.rec T.squash₁ (λ { (i , w) → T.map (i ,_) (Iso.fun S.PathIdTrunc₀Iso w) })
        (same S.∣ f ∣₂ S.∣ g ∣₂)

    module Z = J.Test (Lower.below h p) kernel

  abstract
    restriction : (j : S₊ 6 → fiber (fst h) refl)
      → ((x : S₊ 6) → fst (j x) ≡ toSusp (S₊∙ 6) x)
      → Kills (pull j (EM A 17)) (λ i → inducedFun-EM (q i) 17 ∘_)
    restriction j a = Z.restriction refl j a (E.Constant.constant 18 (pt (EM∙ A 18)))
