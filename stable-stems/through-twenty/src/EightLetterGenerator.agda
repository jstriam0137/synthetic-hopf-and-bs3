{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EightLetterGenerator where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)

private module EightLetterCyclic where
  -- Without localization, use the degree-24 column to annihilate the
  -- entire kernel of restriction to the bottom sphere in degree 23.
  open import Cubical.Foundations.Equiv
  open import Cubical.Foundations.Function using (_∘_)
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Functions.Embedding using (isEmbedding)
  open import Cubical.Algebra.AbGroup.Base using (AbGroup)
  open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
  open import Cubical.Homotopy.Connected using (isConnectedPath; isConnectedSubtr)
  open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
  open import Cubical.ZCohomology.Base using (coHomK-ptd)
  open import CohomologyCoordinates using (Coordinates; realize; module With)
  open import DividedCoordinates using (cup)
  open import FiveColumns using (module Summands)
  open import EightLetterRestriction using (V; encode; u; module Extend)
  import JamesWordClasses
  open JamesWordClasses.At 6 using (linear; quadratic; cubic)
  import EightLetterRestriction as R
  import EightLetterTest as Test
  import EightLetterProduct as Product
  import EightLetterExtension as M
  import TripleEM
  import EightLetterColumns
  import Cubical.Homotopy.EilenbergMacLane.GroupStructure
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

  module On (h : Ω (S₊∙ 9) →∙ Ω (S₊∙ 17))
    (p : S.∣ u ∘ fst h ∣₂ ≡ S.∣ quadratic ∘ fst encode ∣₂)
    (A : AbGroup ℓ-zero) (I : Type₀) (B : I → AbGroup ℓ-zero)
    (q : (i : I) → AbGroupHom A (B i)) (all : (x y : fst A) → Equalized (λ i → fst (q i)) x y) where
    private
      module N = R.On A
      module E = M.On A
      module Q = Summands V (S₊∙ 8) A 24
      module J = CyclicColumns.For.At (S₊∙ 8) V
        (isConnectedSubtr 3 14 (isConnectedPath 17 (sphereConnected 17) _ _)) (fst h) A I B q 22

      mixed : (coHomK-ptd 24 →∙ EM∙ A 24) ≃ S.∥ (V → S₊ 8 → EM A 24) ∥₂
      mixed = compEquiv (Shift.On.shift 8 14 A g , Shift.On.shifts 8 14 A g)
        (compEquiv (realize 16 u (S₊∙ 8 →∙ EM∙ A 24 ∙) ,
          subst (Coordinates 16 u) (sym (With.sphere A 8 16)) N.sixteen)
          (S.map Q.forget , Q.mixed (N.away 1 7 7 refl)))
        where
        g = cup 8 16

      input = S.∥ (V → S₊ 8 → EM A 24) ∥₂
      read : (i : I) → (typ (coHomK-ptd 24) → EM (B i) 24) → S.∥ (V → S₊ 8 → EM (B i) 24) ∥₂
      read i f = S.∣ (λ v x → f (fst (fst (fst (cup 8 16)) (u v)) x)) ∣₂

      abstract
        same : (x y : input) → Equalized (λ i → S.map (J.transform i)) x y
        same x y = T.map (λ { (i , e) → i ,
          (cong (S.map (J.transform i)) (sym (secEq mixed x)) ∙ cong (read i) e
            ∙ cong (S.map (J.transform i)) (secEq mixed y)) })
          (CyclicCoordinate.On.equalize A I B q all 23 (invEq mixed x) (invEq mixed y))

        kernel : Kills (Extend.compare A 24 (fst h)) J.transform
        kernel f g r = T.rec T.squash₁ (λ { (i , w) → T.map (i ,_) (Iso.fun S.PathIdTrunc₀Iso w) })
          (same S.∣ f ∣₂ S.∣ g ∣₂)

      module Z = J.Test (EightLetterColumns.On.below h p) kernel

    abstract
      restriction : (j : S₊ 8 → fiber (fst h) refl)
        → ((x : S₊ 8) → fst (j x) ≡ toSusp (S₊∙ 8) x)
        → Kills (pull j (EM A 23)) (λ i → inducedFun-EM (q i) 23 ∘_)
      restriction j a = Z.restriction refl j a (E.Constant.constant 24 (pt (EM∙ A 24)))

open import Cubical.Foundations.Isomorphism using (invIso)
open import Cubical.Functions.Embedding using (isEquiv→isEmbedding)
open import Cubical.Data.Sigma using (fiberProjIso)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'-comm)
open import Cubical.Algebra.AbGroup.Base using (Group→AbGroup)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (idGroupHom)
open import FibreCohomology using (fibre)
open import SixFibreDetection using (All)
open import EightLetterComparison using (James; Agreement)
import EightLetterFibre as F₀
import EightLetterRestriction as R
import EightLetterColumns

import CyclicThree
import CyclicRestriction
import CyclicDetection
open F₀ using (X)
module On (h : James) (p : Agreement h) where
  open F₀.On h p using (module F; module G; j; period)
  H = π'Gr 21 G.fib
  A = Group→AbGroup H (π'-comm 20 {A = G.fib})
  module L = CyclicThree.On.Period A period
  private
    module C = CyclicRestriction.On A (fst A) L.B L.q
    module M = CyclicDetection.With A (fst A) L.B L.q
    comparison = EightLetterColumns.On.embedding h (snd p)
    abstract
      projection : isConnectedFun 16 (λ (a : typ F.fib) → fst a)
      projection x = isConnectedRetractFromIso 16
        (invIso (fiberProjIso _ (λ x → fst h x ≡ refl) x))
        (isConnectedPath 16 (isConnectedPath 17 (sphereConnected 17) _ _) _ _)

      first : isConnected 9 (typ F.fib)
      first = connectedFunPresConnected 9 {f = fst}
        (isConnectedPath 9 (sphereConnected 9) _ _) (isConnectedFunSubtr 9 7 _ projection)

      second : isConnected 15 (typ G.fib)
      second = isConnectedFunCancel' (fst j) fst 15 projection
        (isConnectedFunSubtr 15 1 _ (isConnectedσ 7 {A = X} (sphereConnected 8))) (pt F.fib)

      acyclic : All G.fib 21
      acyclic B = fibre (fst j) (isConnectedSubtr 3 6 first) B 21
        (isEquiv→isEmbedding (R.restriction (fst h) refl (fst j) (λ _ → refl)
          B 22 (comparison B))) (pt F.fib)

      cyclic : C.At.Bound 22 G.fib
      cyclic = C.At.fibre 22 (fst j) (isConnectedSubtr 3 6 first)
        (λ Y → R.restriction (fst h) refl (fst j) (λ _ → refl) Y 22 (comparison Y))
        (EightLetterCyclic.On.restriction h (snd p) A (fst A) L.B L.q L.all (fst j) (λ _ → refl))
        (pt F.fib) (pt G.fib)

  abstract
    generates : T.∥ Σ[ a ∈ fst H ] isSurjective (L.powers a) ∥₁
    generates = T.map (λ { (a , w) → a , L.onto a w })
      (M.annihilate 21 G.fib (isConnectedSubtr 3 12 second) acyclic cyclic idGroupHom)
