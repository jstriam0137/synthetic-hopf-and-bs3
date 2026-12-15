{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineSpectrumToda where

-- The bracket ⟨η₁₃,ν₁₄,η₁₇⟩ is the generator of the sixth stem.
module Detection where
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Data.List.Base using ([]; _∷_)
  open import Cubical.Data.Nat.Base using (ℕ)
  open import Cubical.Data.Nat.Order using (≤-refl)
  open import Cubical.HITs.Pushout.Base using (cofib∙)
  open import Cubical.Relation.Nullary using (¬_)
  open import Cubical.Homotopy.Group.Base using (1π')
  open import Cubical.Algebra.AbGroup.Base using (AbGroupStr)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
  open import HopfInvariantOne.Algebra.AdmissibleWords using (Word)
  import HopfInvariantOne.Algebra.AdemWordCancellation as Check
  import HopfInvariantOne.SteenrodSource.TotalSquares as Total
  import HopfInvariantOne.SteenrodSource.TotalAdem as Adem
  import HopfInvariantOne.Geometry.TotalModTwoExponent as Exp
  import HopfInvariantOne.Geometry.ReducedSquaresIntoTotal as Reduced
  open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom)
  open import HopfInvariantOne.Geometry.SuspendedSqWitness using (Witness)
  open import HopfProducts using (module Suspensions)
  import NineSpectrumTest
  import Toda

  -- Sq² Sq⁴ Sq² = Sq⁴ Sq⁴ + Sq⁷ Sq¹. The terms on the right
  -- vanish because the complex has no cells in degrees 14 and 17.
  abstract
    sq242 : NineSpectrumTest.Relation
    sq242 {X} x one four = E.faithful 21 _ _
      (E.word-agrees 13 (2 ∷ 4 ∷ 2 ∷ []) x ∙ sym (A.+IdR _)
        ∙ cong (C.value (2 ∷ 4 ∷ 2 ∷ []) A.+_) (sym gaps)
        ∙ C.cancels 5 ((2 ∷ 4 ∷ 2 ∷ []) ∷ rest) refl
        ∙ sym (IsGroupHom.pres1 (E.embed 21 .snd)))
      where
      module E = Reduced.At X
      module T = Total.Construction (typ X)
      module A = AbGroupStr (T.total .snd)
      module O = Adem.Construction (typ X)
      module C = Check.At.With T.total O.action (Exp.At.double-zero (typ X)) (E.embed 13 .fst x)
      open import Cubical.Data.List.Base using (List)
      open import Cubical.Data.Nat.Base using (_+_)

      rest : List Word
      rest = (4 ∷ 4 ∷ []) ∷ (7 ∷ 1 ∷ []) ∷ []

      after : (n a : ℕ) {y : E.Red n} → y ≡ 0ₕ∙ n → SqRed⁺ n a y ≡ 0ₕ∙ (n + a)
      after n a p = cong (SqRed⁺ n a) p ∙ IsGroupHom.pres1 (SqRed⁺Hom {A = X} n a .snd)

      drop : (w : Word) (ws : List Word) → E.reduced-word 13 w x ≡ 0ₕ∙ (Reduced.output 13 w)
        → C.read ws ≡ A.0g → C.read (w ∷ ws) ≡ A.0g
      drop w ws p z = cong₂ A._+_ (sym (E.word-agrees 13 w x)
        ∙ cong (E.embed (Reduced.output 13 w) .fst) p
        ∙ IsGroupHom.pres1 (E.embed (Reduced.output 13 w) .snd)) z ∙ A.+IdL A.0g

      gaps : C.read rest ≡ A.0g
      gaps = drop (4 ∷ 4 ∷ []) _ (after 17 4 four)
        (drop (7 ∷ 1 ∷ []) [] (after 14 7 one) refl)

  import NuBar as N
  open N.Detection using (module E; module W)
  import CayleyDicksonPointedProjection as Hopf
  import StemThree.SphereThomSqFour as Q
  module A = Hopf.Q.Hopf.Uniform
  module V = Suspensions 3 Hopf.projection-pointed
  module H = V.S.Square 4 4 ≤-refl (Q.Family.witness A.family A.northChart A.totalEquiv)
  module B = Toda.Triple N.η₁₃ N.ν₁₄ (E.marked 14)

  private
    abstract
      middle : Witness (cofib∙ (fst (V.marked 9))) 14 4 (H.bound 10)
      middle = subst (λ u → Witness (cofib∙ (fst u)) 14 4 (H.bound 10)) (V.agrees 9) (H.persists 10)
      third : Witness (cofib∙ (fst (E.marked 15))) 18 2 (W.bound 16)
      third = subst (λ u → Witness (cofib∙ (fst u)) 18 2 (W.bound 16)) (E.agrees 15) (W.persists 16)

  abstract
    detects : (p : B.Left) (q : B.Right) → ¬ (B.value p q ≡ 1π' 19)
    detects p q = NineSpectrumTest.Test.nonzero N.η₁₃ N.ν₁₄ (E.marked 15)
      N.Detection.middle middle third (B.extension p) (B.coextension q)
      (B.restrict p) (B.lift q) sq242

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (secEq)
open import Cubical.Foundations.Pointed using (_∘∙_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Empty as Empty using ()
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim; ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv)
open import StableStems.Range using (module Stem)
open import StableStems.Vanishing using (fourth-stem; fifth-stem)
open import MarkedSixth using (sixth-stem; sixth-stem-at-one; ν²)
import NuBar as N
module E = N.Detection.E
import NineSpectrumShuffle as Shuffle

module T = Detection.B
private
  abstract
    first-zero : ∣ N.η₁₃ ∘∙ N.ν₁₄ ∣₂ ≡ 1π' 17
    first-zero = isContr→isProp (fourth-stem 7) _ _
    second-zero : ∣ N.ν₁₄ ∘∙ E.marked 14 ∣₂ ≡ 1π' 18
    second-zero = isContr→isProp (fourth-stem 8) _ _

module Bracket = T.Unique.Defined (fifth-stem 6) (fifth-stem 7) first-zero second-zero

private
  e = sixth-stem 5
  G = π'Gr 18 (S₊∙ 10)
  module H = GroupStr (snd G)
  post = π'∘∙Hom 18 N.ν₁₀
  z : fst (Stem.G 6 5)
  z = ∣ Stem.suspend 6 ν² 5 ∣₂
  u : fst G
  u = fst post z
  open IsGroupHom

  module Chart {X Y : Group₀} (c : GroupEquiv (ℤGroup/ 2) X) (h : GroupHom X Y)
    (w : fst X) (mark : fst (fst c) (1 , tt) ≡ w) where
    module A = GroupStr (snd X)
    module B = GroupStr (snd Y)
    y = fst h w

    abstract
      identify : (x : fst X) → (x ≡ A.1g → Empty.⊥) → x ≡ w
      identify x nz = sym (secEq (fst c) x) ∙ cong (fst (fst c)) (at-one _ (secEq (fst c) x))
        ∙ mark
        where
        at-one : (b : fst (ℤGroup/ 2)) → fst (fst c) b ≡ x → b ≡ (1 , tt)
        at-one = ℤ/2-elim {A = λ b → fst (fst c) b ≡ x → b ≡ (1 , tt)}
          (λ a → Empty.rec (nz (sym a ∙ pres1 (snd c)))) (λ _ → refl)

      twice : y B.· y ≡ B.1g
      twice = sym (pres· (snd h) w w) ∙ cong (fst h)
        (cong₂ A._·_ (sym mark) (sym mark)
          ∙ sym (pres· (snd c) (1 , tt) (1 , tt)) ∙ pres1 (snd c)) ∙ pres1 (snd h)

      sign : B.inv y ≡ y
      sign = sym (B.·IdR _) ∙ cong (B.inv y B.·_) (sym twice) ∙ B.·Assoc _ _ _
        ∙ cong (B._· y) (B.·InvL y) ∙ B.·IdL _

  module C = Chart e post z (sixth-stem-at-one 5)

  abstract
    identify : (p : T.Left) (q : T.Right) → T.value p q ≡ z
    identify p q = C.identify (T.value p q) (Detection.detects p q)

  module J = Shuffle.At N.ν₁₀ N.η₁₃ N.ν₁₄ (E.marked 14)

  abstract
    right : PT.∥ T.Right ∥₁
    right = PT.map snd Bracket.choices

    slide : (x : N.T.Target) → N.T.InBracket x →
      ST.map (_∘∙ E.marked 15) x ≡ u
    slide x a = J.on-classes (isConnectedSubtr 3 8 (sphereConnected 10)) x z
      a right identify ∙ C.sign

abstract
  -- Every representative of ⟨η₁₃,ν₁₄,η₁₇⟩ gives the same marked square.
  bracket : (x : T.Target) → T.InBracket x → x ≡ ∣ Stem.suspend 6 ν² 5 ∣₂
  bracket x = PT.rec (ST.squash₂ _ _) λ { (p , q , a) → sym a ∙ identify p q }

  -- This identity already holds one sphere below the stable range.
  ν̄η : ST.map (_∘∙ E.marked 15) N.ν̄ ≡ u
  ν̄η = slide N.ν̄ N.member
