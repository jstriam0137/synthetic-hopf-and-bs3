{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TenLetterGenerator where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Loopspace using (Ω)

private module TenLetterCyclic where
  -- The mixed degree-30 column has a single coordinate.
  -- Quotienting the coefficients by a line equalizes any two inputs.
  open import Cubical.Foundations.Equiv
  open import Cubical.Foundations.Function using (_∘_)
  open import Cubical.Foundations.GroupoidLaws using (lUnit)
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Functions.Embedding using (isEmbedding)
  open import Cubical.Data.Nat using (ℕ; _+_)
  open import Cubical.Algebra.AbGroup.Base using (AbGroup)
  open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
  open import Cubical.HITs.Susp using (north; south; merid)
  open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
  open import Cubical.Homotopy.Connected using (isConnectedPath; isConnectedSubtr)
  open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; 0ₖ)
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (Iso-EM-ΩEM+1)
  open import Cubical.ZCohomology.Base using (coHomK-ptd)
  open import CohomologyCoordinates using (Coordinates; realize; transport-coordinates; module With)
  open import DividedCoordinates using (cup)
  open import FiveColumns using (module Summands)
  open import TenLetterRestriction using (U; V; encode; u; module Extend; module Domain)
  import JamesWordClasses
  open JamesWordClasses.At 8 using (linear; quadratic; cubic)
  import TenLetterRestriction as R
  import WordExtension as M
  import TenLetterColumns
  import CoefficientShift as Shift
  open import Cubical.HITs.Susp using (toSusp)
  open import FibreCohomology using (pull)
  open import CyclicSections using (Kills; Equalized)
  open import Cubical.Algebra.AbGroup.Base using (AbGroupHom)
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (inducedFun-EM)
  import Cubical.HITs.PropositionalTruncation as T
  import CyclicCoordinate
  import CyclicColumns

  module On (h : Ω (S₊∙ 11) →∙ Ω (S₊∙ 21))
    (p : S.∣ u ∘ fst h ∣₂ ≡ S.∣ quadratic ∘ fst encode ∣₂)
    (A : AbGroup ℓ-zero) (I : Type₀) (B : I → AbGroup ℓ-zero)
    (q : (i : I) → AbGroupHom A (B i)) (all : (x y : fst A) → Equalized (λ i → fst (q i)) x y) where
    private
      module N = R.On A
      module E = M.On 8 R.letters V R.high A
      module Q = Summands V (S₊∙ 10) A 30
      module J = CyclicColumns.For.At (S₊∙ 10) V
        (isConnectedSubtr 3 18 (isConnectedPath 21 (sphereConnected 21) _ _)) (fst h) A I B q 28

      mixed : (coHomK-ptd 30 →∙ EM∙ A 30) ≃ S.∥ (V → S₊ 10 → EM A 30) ∥₂
      mixed = compEquiv (Shift.On.shift 10 18 A g , Shift.On.shifts 10 18 A g)
        (compEquiv (realize 20 u (S₊∙ 10 →∙ EM∙ A 30 ∙) ,
          subst (Coordinates 20 u) (sym (With.sphere A 10 20)) N.twenty)
          (S.map Q.forget , Q.mixed (N.away 1 9 9 refl)))
        where
        g = cup 10 20

      input = S.∥ (V → S₊ 10 → EM A 30) ∥₂
      read : (i : I) → (typ (coHomK-ptd 30) → EM (B i) 30) → S.∥ (V → S₊ 10 → EM (B i) 30) ∥₂
      read i f = S.∣ (λ v x → f (fst (fst (fst (cup 10 20)) (u v)) x)) ∣₂

      abstract
        same : (x y : input) → Equalized (λ i → S.map (J.transform i)) x y
        same x y = T.map (λ { (i , e) → i ,
          (cong (S.map (J.transform i)) (sym (secEq mixed x)) ∙ cong (read i) e
            ∙ cong (S.map (J.transform i)) (secEq mixed y)) })
          (CyclicCoordinate.On.equalize A I B q all 29 (invEq mixed x) (invEq mixed y))

        kernel : Kills (Extend.compare A 30 (fst h)) J.transform
        kernel f g r = T.rec T.squash₁ (λ { (i , w) → T.map (i ,_) (Iso.fun S.PathIdTrunc₀Iso w) })
          (same S.∣ f ∣₂ S.∣ g ∣₂)

      module Z = J.Test (TenLetterColumns.On.below h p) kernel

    abstract
      restriction : (j : S₊ 10 → fiber (fst h) refl)
        → ((x : S₊ 10) → fst (j x) ≡ toSusp (S₊∙ 10) x)
        → Kills (pull j (EM A 29)) (λ i → inducedFun-EM (q i) 29 ∘_)
      restriction j a = Z.restriction refl j a (E.Constant.constant 30 (pt (EM∙ A 30)))

open import Cubical.Functions.Embedding using (isEquiv→isEmbedding)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'-comm; 1π')
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Algebra.AbGroup.Base using (Group→AbGroup)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (idGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import FibreCohomology using (fibre; down)
open import SixFibreDetection using (All; detect)
open import TenLetterComparison using (James; Agreement)
import TenLetterFibre as F₀
import TenLetterRestriction as R
import TenLetterColumns

import CyclicThree
import CyclicRestriction
import CyclicDetection
open F₀ using (X)
module On (h : James) (p : Agreement h) where
  open F₀.On h p using (module F; module G; j; period; connected; target)
  H = π'Gr 27 G.fib
  A = Group→AbGroup H (π'-comm 26 {A = G.fib})
  module L = CyclicThree.On.Period A period
  private
    module C = CyclicRestriction.On A (fst A) L.B L.q
    module M = CyclicDetection.With A (fst A) L.B L.q
    comparison = TenLetterColumns.On.embedding h (snd p)
    abstract
      acyclic : All G.fib 27
      acyclic B = fibre (fst j) (isConnectedSubtr 3 8 target) B 27
        (isEquiv→isEmbedding (R.restriction (fst h) refl (fst j) (λ _ → refl)
          B 28 (comparison B))) (pt F.fib)

      cyclic : C.At.Bound 28 G.fib
      cyclic = C.At.fibre 28 (fst j) (isConnectedSubtr 3 8 target)
        (λ Y → R.restriction (fst h) refl (fst j) (λ _ → refl) Y 28 (comparison Y))
        (TenLetterCyclic.On.restriction h (snd p) A (fst A) L.B L.q L.all (fst j) (λ _ → refl))
        (pt F.fib) (pt G.fib)

  abstract
    generates : T.∥ Σ[ a ∈ fst H ] isSurjective (L.powers a) ∥₁
    generates = T.map (λ { (a , w) → a , L.onto a w })
      (M.annihilate 27 G.fib (isConnectedSubtr 3 26 connected) acyclic cyclic idGroupHom)
