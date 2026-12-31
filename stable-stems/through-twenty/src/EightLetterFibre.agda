{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EightLetterFibre where

-- The fibre of the comparison S⁸ → fib(H₂ : ΩS⁹ → ΩS¹⁷)
-- has trivial π₂₁ and its π₂₂ is killed by 3. This is precisely
-- the correction to exactness needed on the fourteenth diagonal.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)

private module EightLetterObstruction where
  -- Without localization, use the degree-24 column to annihilate the
  -- entire kernel of restriction to the bottom sphere in degree 23.
  open import Cubical.Foundations.Equiv
  open import Cubical.Foundations.Function using (_∘_)
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Functions.Embedding using (isEmbedding)
  open import Cubical.Data.Nat using (_+_)
  open import Cubical.Algebra.AbGroup.Base using (AbGroup)
  open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
  open import Cubical.Homotopy.Connected using (isConnectedPath; isConnectedSubtr)
  open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
  open import Cubical.ZCohomology.Base using (coHomK-ptd)
  open import CohomologyCoordinates using (Coordinates; realize; transport-coordinates; module With)
  open import DividedCoordinates using (cup)
  open import FiveColumns using (module Summands)
  open import EightLetterRestriction using (U; V; encode; u; module Extend)
  import JamesWordClasses
  open JamesWordClasses.At 6 using (linear; quadratic; cubic)
  import EightLetterRestriction as R
  import EightLetterTest as Test
  import EightLetterProduct as Product
  import EightLetterExtension as M
  import TripleEM
  import EightLetterColumns
  import Cubical.Homotopy.EilenbergMacLane.GroupStructure
  open import Cubical.ZCohomology.GroupStructure using (_+ₖ_)
  open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣_; _⌣ₖ_)
  import WordClasses
  import CoefficientShift as Shift
  import OddJames as O
  import SuspensionColumns as Columns

  open import Cubical.HITs.Susp using (toSusp)
  open import FibreCohomology using (pull)
  open import TorsionSections using (Kills)
  import TorsionColumns

  module On (h : Ω (S₊∙ 9) →∙ Ω (S₊∙ 17))
    (p : S.∣ u ∘ fst h ∣₂ ≡ S.∣ quadratic ∘ fst encode ∣₂)
    (A : AbGroup ℓ-zero) where
    private
      module N = R.On A
      module E = M.On A
      module Q = Summands V (S₊∙ 8) A 24
      module T = TripleEM.On A

      eight : Coordinates 8 linear (EM∙ A 8)
      eight = WordClasses.First.linear A 7 Test.connected linear (λ _ _ → refl)

      second : Coordinates 16 quadratic (EM∙ A 16)
      second = WordClasses.Step.raise A 7 6 linear quadratic (Shift.On.shift 8 6 A (cup 8 8))
        (Shift.On.shifts 8 6 A (cup 8 8)) (λ f w x → With.At.add A 15 f _ _) eight

      abstract
        basis : Coordinates 24 (cubic ∘ fst encode) (EM∙ A 24)
        basis = transport-coordinates encode 24 cubic (EM∙ A 24)
          (WordClasses.Step.raise A 7 14 quadratic cubic (Shift.On.shift 8 14 A (cup 8 16))
            (Shift.On.shifts 8 14 A (cup 8 16)) (λ f w x → With.At.add A 23 f _ _) second)

      mixed : (coHomK-ptd 24 →∙ EM∙ A 24) ≃ S.∥ (V → S₊ 8 → EM A 24) ∥₂
      mixed = compEquiv (Shift.On.shift 8 14 A g , Shift.On.shifts 8 14 A g)
        (compEquiv (realize 16 u (S₊∙ 8 →∙ EM∙ A 24 ∙) ,
          subst (Coordinates 16 u) (sym (With.sphere A 8 16)) N.sixteen)
          (S.map Q.forget , Q.mixed (N.away 1 7 7 refl)))
        where
        g = cup 8 16

      t : U → typ (coHomK-ptd 24)
      t = cubic ∘ fst encode
      times : S.∥ (U → EM A 24) ∥₂ → S.∥ (U → EM A 24) ∥₂
      times = S.map (λ (f : U → EM A 24) x → T.triple 24 (f x))
      product : S.∣ (λ w → linear (fst encode w) ⌣ₖ u (fst h w)) ∣₂
        ≡ S.∣ (λ w → t w +ₖ (t w +ₖ t w)) ∣₂
      product = cong (S.∣ linear ∘ fst encode ∣₂ ⌣_) p
        ∙ cong (S.map (_∘ fst encode)) Product.mixed

      module C = Columns.For.On (S₊∙ 8) V
        (isConnectedSubtr 3 14 (isConnectedPath 17 (sphereConnected 17) _ _)) (fst h) A
      abstract
        square : (f : coHomK-ptd 24 →∙ EM∙ A 24) →
          C.column 24 (fst mixed f) ≡ times (realize 24 t (EM∙ A 24) f)
        square f = cong S.∣_∣₂ (E.Product.mixed f (fst h) u)
          ∙ cong (S.map (fst f ∘_)) product
          ∙ cong S.∣_∣₂ (funExt λ x → With.At.add A 23 f (t x) (t x +ₖ t x)
            ∙ cong (Cubical.Homotopy.EilenbergMacLane.GroupStructure._+ₖ_ {G = A} {n = 24} (fst f (t x)))
              (With.At.add A 23 f (t x) (t x)))

      module J = TorsionColumns.For.Positive (S₊∙ 8) V
        (isConnectedSubtr 3 14 (isConnectedPath 17 (sphereConnected 17) _ _)) (fst h) A 22
      input = S.∥ (V → S₊ 8 → EM A 24) ∥₂
      output = S.∥ (U → EM A 24) ∥₂
      B : (coHomK-ptd 24 →∙ EM∙ A 24) ≃ output
      B = realize 24 t (EM∙ A 24) , basis
      transfer : output → input
      transfer = fst mixed ∘ invEq B
      act : (coHomK-ptd 24 →∙ EM∙ A 24) → coHomK-ptd 24 →∙ EM∙ A 24
      act f = (T.triple 24 , refl) ∘∙ f

      abstract
        image : (x : input) → transfer (C.column 24 x) ≡ S.map J.transform x
        image x = cong (transfer ∘ C.column 24) (sym (secEq mixed x)) ∙ cong transfer (square y)
          ∙ cong (fst mixed) (retEq B (act y)) ∙ cong (S.map J.transform) (secEq mixed x)
          where
          y : coHomK-ptd 24 →∙ EM∙ A 24
          y = invEq mixed x

        kernel : Kills (Extend.compare A 24 (fst h)) J.transform
        kernel f g r = Iso.fun S.PathIdTrunc₀Iso
          (sym (image S.∣ f ∣₂) ∙ cong (transfer ∘ S.∣_∣₂) r ∙ image S.∣ g ∣₂)

      module Z = J.Test (EightLetterColumns.On.below h p A) kernel

    abstract
      restriction : (j : S₊ 8 → fiber (fst h) refl)
        → ((x : S₊ 8) → fst (j x) ≡ toSusp (S₊∙ 8) x)
        → Kills (pull j (EM A 23)) (T.triple 23 ∘_)
      restriction j a = Z.restriction refl j a (E.Constant.constant 24 (pt (EM∙ A 24)))

open import Cubical.Foundations.Isomorphism using (invIso)
open import Cubical.Functions.Embedding using (isEquiv→isEmbedding)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (fiberProjIso)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (toSuspPointed)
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
open import EightLetterComparison using (James; Agreement)
import JamesBottomLift as Lift
import EightLetterRestriction as R

import EightLetterColumns
import TorsionRestriction
import TorsionDetection
open IsGroupHom

X = S₊∙ 8
Z = Ω (S₊∙ 17)
σ = toSuspPointed X

module On (h : James) (p : Agreement h) where
  module F = π'LES h
  j = Lift.FibreLift.lift h σ (fst p)
  module G = π'LES j
  include = G.A→B 21
  private
    H = π'Gr 21 G.fib
    A = Group→AbGroup H (π'-comm 20 {A = G.fib})
    module R' = TorsionRestriction.On A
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

      bound : R'.At.Bound 22 G.fib
      bound = R'.At.fibre 22 (fst j) (isConnectedSubtr 3 6 first)
        (R.restriction (fst h) refl (fst j) (λ _ → refl) A 22 (comparison A))
        (EightLetterObstruction.On.restriction h (snd p) A (fst j) (λ _ → refl))
        (pt F.fib) (pt G.fib)

  abstract
    fourteen : isContr (π' 14 G.fib)
    fourteen = detect 13 G.fib (isConnectedSubtr 3 12 second)
      (λ B → down B 14 (down B 15 (down B 16 (down B 17 (down B 18 (down B 19 (down B 20 (acyclic B))))))))

    twenty-one : isContr (π' 21 G.fib)
    twenty-one = detect 20 G.fib (isConnectedSubtr 3 12 second) acyclic

    period : (x : fst H) → pos 3 ℤ[ H ]· x ≡ 1π' 22
    period = TorsionDetection.With.annihilate A 21 G.fib (isConnectedSubtr 3 12 second)
      acyclic bound idGroupHom

    onto : isSurjective include
    onto x = G.Ker-B→fib⊂Im-A→B 20 x (isContr→isProp twenty-one _ _)

    kernel : (x : π' 22 X) → isInKer include x → pos 3 ℤ[ π'Gr 21 X ]· x ≡ 1π' 22
    kernel x r = T.rec (S.squash₂ _ _) (λ { (v , t) → cong (pos 3 ℤ[ π'Gr 21 X ]·_) (sym t)
      ∙ sym (homPresℤ· (G.fib→A 21) v (pos 3)) ∙ cong (fst (G.fib→A 21)) (period v)
      ∙ pres1 (snd (G.fib→A 21)) }) (G.Ker-A→B⊂Im-fib→A 21 x r)
