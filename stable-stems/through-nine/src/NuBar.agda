{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NuBar where

-- The singleton Toda bracket ⟨ν,η,ν⟩. Its detection uses three
-- marked Hopf maps on the adjacent pairs of cells.
module Detection where
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Equiv using (idEquiv)
  open import Cubical.Foundations.Isomorphism using (isoToEquiv; compIso; iso)
  open import Cubical.Data.List.Base using ([]; _∷_)
  open import Cubical.Data.Nat.Base using (ℕ)
  open import Cubical.Data.Nat.Order using (≤-refl; <→≢)
  open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
  open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
  open import Cubical.HITs.Susp.Base using (north)
  open import Cubical.HITs.Pushout.Base using (cofib∙)
  import Cubical.HITs.PropositionalTruncation as PT
  open import Cubical.Relation.Nullary using (¬_)
  open import Cubical.Homotopy.Hopf using (module S¹Hopf)
  open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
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
  import HopfInvariantOne.Geometry.Mod2SphereThom as Thom
  import StemSeven.TopWitness as Top
  open import HopfProducts using (module Suspensions)
  import FourCell
  import Toda

  -- Sq⁴ Sq² Sq⁴ = Sq⁴ Sq⁵ Sq¹ + Sq⁹ Sq¹ + Sq⁸ Sq² + Sq² Sq⁸.
  -- The four other terms start in degrees 11, 12 or 18, all absent.
  abstract
    sq424 : FourCell.Relation
    sq424 {X} x one two eight = E.faithful 20 _ _
      (E.word-agrees 10 (4 ∷ 2 ∷ 4 ∷ []) x ∙ sym (A.+IdR _)
        ∙ cong (C.value (4 ∷ 2 ∷ 4 ∷ []) A.+_) (sym gaps)
        ∙ C.cancels 5 ((4 ∷ 2 ∷ 4 ∷ []) ∷ rest) refl
        ∙ sym (IsGroupHom.pres1 (E.embed 20 .snd)))
      where
      module E = Reduced.At X
      module T = Total.Construction (typ X)
      module A = AbGroupStr (T.total .snd)
      module O = Adem.Construction (typ X)
      module C = Check.At.With T.total O.action (Exp.At.double-zero (typ X)) (E.embed 10 .fst x)
      open import Cubical.Data.List.Base using (List)
      open import Cubical.Data.Nat.Base using (_+_)

      rest : List Word
      rest = (4 ∷ 5 ∷ 1 ∷ []) ∷ (9 ∷ 1 ∷ []) ∷ (8 ∷ 2 ∷ []) ∷ (2 ∷ 8 ∷ []) ∷ []

      after : (n a : ℕ) {y : E.Red n} → y ≡ 0ₕ∙ n → SqRed⁺ n a y ≡ 0ₕ∙ (n + a)
      after n a p = cong (SqRed⁺ n a) p ∙ IsGroupHom.pres1 (SqRed⁺Hom {A = X} n a .snd)

      drop : (w : Word) (ws : List Word) → E.reduced-word 10 w x ≡ 0ₕ∙ (Reduced.output 10 w)
        → C.read ws ≡ A.0g → C.read (w ∷ ws) ≡ A.0g
      drop w ws p z = cong₂ A._+_ (sym (E.word-agrees 10 w x)
        ∙ cong (E.embed (Reduced.output 10 w) .fst) p
        ∙ IsGroupHom.pres1 (E.embed (Reduced.output 10 w) .snd)) z ∙ A.+IdL A.0g

      gaps : C.read rest ≡ A.0g
      gaps = drop (4 ∷ 5 ∷ 1 ∷ []) _ (after 16 4 (after 11 5 one))
        (drop (9 ∷ 1 ∷ []) _ (after 11 9 one)
          (drop (8 ∷ 2 ∷ []) _ (after 12 8 two)
            (drop (2 ∷ 8 ∷ []) [] (after 18 2 eight) refl)))

  private
    module Complex where
      open S¹Hopf
      module H = Thom.SphereFamily 0 2 (<→≢ (0 , refl)) north HopfSuspS¹
        (idEquiv (S₊ 1)) (isoToEquiv (compIso (iso TotalHopf→JoinS¹S¹ JoinS¹S¹→TotalHopf
          JoinS¹S¹→TotalHopf→JoinS¹S¹ TotalHopf→JoinS¹S¹→TotalHopf) (IsoSphereJoin 1 1)))
      abstract
        base : Witness (cofib∙ (fst HopfMap)) 2 2 ≤-refl
        base = Top.On.witness (cofib∙ H.projection) 1 PT.∣ H.classes ∣₁

  module E = Suspensions 1 HopfMap
  module W = E.S.Square 2 2 ≤-refl Complex.base
  abstract
    middle : Witness (cofib∙ (fst (E.marked 10))) 13 2 (W.bound 11)
    middle = subst (λ u → Witness (cofib∙ (fst u)) 13 2 (W.bound 11)) (E.agrees 10) (W.persists 11)

  module Test (ν : S₊∙ 7 →∙ S₊∙ 4) (w : Witness (cofib∙ (fst ν)) 4 4 ≤-refl) where
    private
      module N = Suspensions 3 ν
      module V = N.S.Square 4 4 ≤-refl w
      module B = Toda.Triple (N.marked 5) (E.marked 10) (N.marked 9)
      abstract
        first : Witness (cofib∙ (fst (N.marked 5))) 10 4 (V.bound 6)
        first = subst (λ u → Witness (cofib∙ (fst u)) 10 4 (V.bound 6)) (N.agrees 5) (V.persists 6)
        third : Witness (cofib∙ (fst (N.marked 10))) 15 4 (V.bound 11)
        third = subst (λ u → Witness (cofib∙ (fst u)) 15 4 (V.bound 11)) (N.agrees 10) (V.persists 11)

    abstract
      detects : (p : B.Left) (q : B.Right) → ¬ (B.value p q ≡ 1π' 18)
      detects p q = FourCell.Test.nonzero (N.marked 5) (E.marked 10) (N.marked 10)
        first middle third (B.extension p) (B.coextension q) (B.restrict p) (B.lift q) sq424

-- The marked element ⟨ν,η,ν⟩ at the first stable sphere of stem eight.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_→∙_; _∘∙_)
open import Cubical.Homotopy.Group.Base using (π')
open import Cubical.Data.Empty using (isProp⊥)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StableStems.Range using (module Stem)
open import StableStems.Vanishing using (fourth-stem; fifth-stem)
open import StableStems.ClassicalLow using (first; first-at-one)
open import HopfProducts using (module Suspensions)
open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
import CayleyDicksonPointedProjection as Hopf
import StemThree.SphereThomSqFour as Thom
import Toda
import MarkedProducts as Marked

ν₁₀ : S₊∙ 13 →∙ S₊∙ 10
ν₁₀ = Suspensions.marked 3 Hopf.projection-pointed 5

η₁₃ : S₊∙ 14 →∙ S₊∙ 13
η₁₃ = Suspensions.marked 1 HopfMap 10

ν₁₄ : S₊∙ 17 →∙ S₊∙ 14
ν₁₄ = Suspensions.marked 3 Hopf.projection-pointed 9

-- First work with arbitrary representatives. All nullhomotopies can be
-- taken under truncation since the fourth and fifth stems vanish.
module Calculation (f : S₊∙ 13 →∙ S₊∙ 10) (g : S₊∙ 14 →∙ S₊∙ 13) (h : S₊∙ 17 →∙ S₊∙ 14)
  (z₁ : isContr (π' 14 (S₊∙ 10))) (z₂ : isContr (π' 17 (S₊∙ 13)))
  (l : isContr (π' 15 (S₊∙ 10))) (r : isContr (π' 18 (S₊∙ 13)))
  (detect : (p : Toda.Triple.Left f g h) (q : Toda.Triple.Right f g h) →
    ¬ (Toda.Triple.value f g h p q ≡ 1π' 18))
  (kill : pos 2 ℤ[ Stem.G 1 10 ]· ∣ g ∣₂ ≡ 1π' 14) where
  module T = Toda.Triple f g h

  private
    abstract
      fg : ∣ f ∘∙ g ∣₂ ≡ 1π' 14
      fg = isContr→isProp z₁ _ _

      gh : ∣ g ∘∙ h ∣₂ ≡ 1π' 17
      gh = isContr→isProp z₂ _ _

  module U = T.Unique l r
  module B = U.Defined fg gh
  open B public using (member; computes; unique) renaming (bracket to ν̄)
  open U public using () renaming (independent to choice-independent)

  abstract
    nonzero : ¬ (ν̄ ≡ 1π' 18)
    nonzero z = PT.rec isProp⊥
      (λ { (p , q) → detect p q (sym (computes p q) ∙ z) }) B.choices

    twice : pos 2 ℤ[ Stem.G 8 0 ]· ν̄ ≡ 1π' 18
    twice = PT.rec (ST.squash₂ _ _) (λ { (p , q) →
      cong (pos 2 ℤ[ Stem.G 8 0 ]·_) (computes p q)
      ∙ Toda.Order.twice f g h l r kill p q }) B.choices

  module Stable = Marked.Stable 8 ν̄ nonzero twice
  module Sphere = Stable.Sphere
  module Spectrum = Stable.Spectrum

private
  module Q = Hopf.Q.Hopf.Uniform
  module Detect = Detection.Test Hopf.projection-pointed
    (Thom.Family.witness Q.family Q.northChart Q.totalEquiv)

  abstract
    twice-η : pos 2 ℤ[ Stem.G 1 10 ]· ∣ η₁₃ ∣₂ ≡ 1π' 14
    twice-η = cong (pos 2 ℤ[ Stem.G 1 10 ]·_) (sym (first-at-one 10))
      ∙ sym (homPresℤ· (GroupEquiv→GroupHom (first 10)) (1 , tt) (pos 2))
      ∙ IsGroupHom.pres1 (snd (first 10))

module Result = Calculation ν₁₀ η₁₃ ν₁₄
  (fourth-stem 4) (fourth-stem 7) (fifth-stem 3) (fifth-stem 6) Detect.detects twice-η
open Result public
