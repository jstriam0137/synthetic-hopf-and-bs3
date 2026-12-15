{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module HopfProducts where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (idEquiv)
open import Cubical.Foundations.Isomorphism using (isoToEquiv; compIso; iso)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order using (≤-refl; <→≢; _<_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
open import Cubical.HITs.Susp.Base using (north; suspFun)
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Homotopy.Hopf using (module S¹Hopf)
open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import HopfInvariantOne.Geometry.SuspendedSqWitness using (Witness)
import HopfInvariantOne.Geometry.IteratedTopSquare as Iter
import HopfInvariantOne.Geometry.Mod2SphereThom as Thom
import StemSeven.TopWitness as Top
import StemSeven.EtaPre as Pre
import StemSeven.SqEight as Eight
open import StemSeven.Projection using (Projection; SphereFibre)
open import StableStems.Range using (module Stem)
open import StableStems.ClassicalLow using (first; first-at-one)
import ThreeCell
import OddSquare

module Adem where
  -- A relation in the Steenrod algebra can detect a composite whenever
  -- every other term starts with a square in the first cohomological gap.
  open import Cubical.Data.List.Base using (List; []; _∷_; map)
  open import Cubical.Algebra.AbGroup.Base using (AbGroupStr)
  open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; 0ₕ∙)
  open import HopfInvariantOne.Algebra.AdmissibleWords using (Word)
  open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom)
  import HopfInvariantOne.Algebra.AdemWordCancellation as Check
  import HopfInvariantOne.SteenrodSource.TotalSquares as Total
  import HopfInvariantOne.SteenrodSource.TotalAdem as Adem
  import HopfInvariantOne.Geometry.TotalModTwoExponent as Exp
  import HopfInvariantOne.Geometry.ReducedSquaresIntoTotal as Reduced
  open ThreeCell using (Relation)

  private
    record Term (u : ℕ) : Type₀ where
      constructor pair
      field
        a b : ℕ
        positive : 0 < b
        below : b < u
      word : Word
      word = a ∷ b ∷ []

    abstract
      consequence : (n u v : ℕ) (ts : List (Term u))
        → Check.normal-parity 2 ((v ∷ u ∷ []) ∷ map Term.word ts) ≡ []
        → Relation n u v
      consequence n u v ts cancel {X} x gap =
        E.faithful _ _ _ (E.word-agrees n (v ∷ u ∷ []) x
          ∙ sym (A.+IdR _)
          ∙ cong (C.value (v ∷ u ∷ []) A.+_) (sym (vanish ts))
          ∙ C.cancels 2 ((v ∷ u ∷ []) ∷ map Term.word ts) cancel
          ∙ sym (IsGroupHom.pres1 (E.embed ((n + u) + v) .snd)))
        where
        module E = Reduced.At X
        module T = Total.Construction (typ X)
        module A = AbGroupStr (T.total .snd)
        module O = Adem.Construction (typ X)
        module C = Check.At.With T.total O.action (Exp.At.double-zero (typ X)) (E.embed n .fst x)

        kill : (t : Term u) → C.value (Term.word t) ≡ A.0g
        kill (pair a b p q) = sym (E.word-agrees n (a ∷ b ∷ []) x)
          ∙ cong (E.embed ((n + b) + a) .fst) (cong (SqRed⁺ (n + b) a) (gap b p q)
            ∙ IsGroupHom.pres1 (SqRed⁺Hom {A = X} (n + b) a .snd))
          ∙ IsGroupHom.pres1 (E.embed ((n + b) + a) .snd)

        vanish : (ws : List (Term u)) → C.read (map Term.word ws) ≡ A.0g
        vanish [] = refl
        vanish (w ∷ ws) = cong₂ A._+_ (kill w) (vanish ws) ∙ A.+IdL A.0g

  -- Sq⁴ Sq⁴ = Sq⁷ Sq¹ + Sq⁶ Sq².
  sq44 : Relation 8 4 4
  sq44 = consequence 8 4 4
    (pair 7 1 (0 , refl) (2 , refl) ∷ pair 6 2 (1 , refl) (1 , refl) ∷ []) refl

  -- Sq² Sq⁸ and Sq⁴ Sq⁶ have the same Sq¹⁰ term.
  sq28 : Relation 10 8 2
  sq28 = consequence 10 8 2
    (pair 9 1 (0 , refl) (6 , refl) ∷ pair 4 6 (5 , refl) (1 , refl)
      ∷ pair 8 2 (1 , refl) (5 , refl) ∷ []) refl

  -- Sq⁸ Sq⁸ = Sq¹⁵ Sq¹ + Sq¹⁴ Sq² + Sq¹² Sq⁴.
  sq88 : Relation 16 8 8
  sq88 = consequence 16 8 8
    (pair 15 1 (0 , refl) (6 , refl) ∷ pair 14 2 (1 , refl) (5 , refl)
      ∷ pair 12 4 (3 , refl) (3 , refl) ∷ []) refl

-- Compare ordinary suspensions, used on cofibers, with the pointed
-- suspension homomorphisms used to define stable representatives.
module Suspensions (s : ℕ) (h : S₊∙ (suc (s + s)) →∙ S₊∙ (suc s)) where
  module S = Iter.SphereMap (s + s) s (fst h)
  marked : (k : ℕ) → Stem.Representative s k
  marked = Stem.suspend s (suspMap (s + s) h)

  abstract
    agrees : (k : ℕ) → S.pointed k ≡ marked k
    agrees zero = Pre.With.to-normal h
    agrees (suc k) = cong (λ z → suspFun (fst z) , refl) (agrees k)
      ∙ Pre.With.to-normal (marked k)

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

η₁₇ : S₊∙ 18 →∙ S₊∙ 17
η₁₇ = E.marked 14

private
  abstract
    twice-η : pos 2 ℤ[ Stem.G 1 14 ]· ∣ η₁₇ ∣₂ ≡ GroupStr.1g (snd (Stem.G 1 14))
    twice-η = cong (pos 2 ℤ[ Stem.G 1 14 ]·_) (sym (first-at-one 14))
      ∙ sym (homPresℤ· (GroupEquiv→GroupHom (first 14)) (1 , tt) (pos 2))
      ∙ IsGroupHom.pres1 (snd (first 14))

-- Any spherical projection with this fiber gives the same two
-- nonvanishing conclusions. No choice of a fiber equivalence is needed.
module Octonionic (h : Projection) (fiber : SphereFibre h) where
  private
    module O = Suspensions 7 h
    module D = Eight.On h fiber
    module Mixed = ThreeCell.Test 7 8 2 (6 , refl) (1 , refl)
      (O.S.pointed 1) (E.S.pointed 14) (D.suspended 2) (W.persists 15)
    module Square = ThreeCell.Test 13 8 8 (6 , refl) (7 , refl)
      (O.S.pointed 7) (O.S.pointed 14) (D.suspended 8) (D.suspended 15)

  ση : fst (Stem.G 8 0)
  ση = ∣ O.marked 1 ∘∙ η₁₇ ∣₂

  σ² : fst (Stem.G 14 0)
  σ² = ∣ O.marked 7 ∘∙ O.marked 14 ∣₂

  abstract
    ση-nonzero : ¬ (ση ≡ GroupStr.1g (snd (Stem.G 8 0)))
    ση-nonzero p = Mixed.nonzero Adem.sq28
      (cong ∣_∣₂ (cong₂ _∘∙_ (O.agrees 1) (E.agrees 14)) ∙ p)

    σ²-nonzero : ¬ (σ² ≡ GroupStr.1g (snd (Stem.G 14 0)))
    σ²-nonzero p = Square.nonzero Adem.sq88
      (cong ∣_∣₂ (cong₂ _∘∙_ (O.agrees 7) (O.agrees 14)) ∙ p)

    twice-ση : pos 2 ℤ[ Stem.G 8 0 ]· ση ≡ GroupStr.1g (snd (Stem.G 8 0))
    twice-ση = sym (homPresℤ· post ∣ η₁₇ ∣₂ (pos 2)) ∙ cong (fst post) twice-η
      ∙ IsGroupHom.pres1 (snd post)
      where
      post : GroupHom (Stem.G 1 14) (Stem.G 8 0)
      post = π'∘∙Hom 17 (O.marked 1)

    twice-σ² : pos 2 ℤ[ Stem.G 14 0 ]· σ² ≡ GroupStr.1g (snd (Stem.G 14 0))
    twice-σ² = OddSquare.twice-representative (fst h) (O.marked 7 ∘∙ O.marked 14)
      (sym (cong₂ (λ f g → fst (f ∘∙ g)) (O.agrees 7) (O.agrees 14)))

-- The original square in the sixth stem is the equal-gap case.
module Quaternionic (h : S₊∙ 7 →∙ S₊∙ 4) (w : Witness (cofib∙ (fst h)) 4 4 ≤-refl) where
  private
    module Q = Suspensions 3 h
    module D = Q.S.Square 4 4 ≤-refl w
    module Square = ThreeCell.Test 5 4 4 (2 , refl) (3 , refl)
      (Q.S.pointed 3) (Q.S.pointed 6) (D.persists 4) (D.persists 7)

  abstract
    ν²-nonzero : ¬ (∣ Q.marked 3 ∘∙ Q.marked 6 ∣₂ ≡ GroupStr.1g (snd (Stem.G 6 0)))
    ν²-nonzero p = Square.nonzero Adem.sq44
      (cong ∣_∣₂ (cong₂ _∘∙_ (Q.agrees 3) (Q.agrees 6)) ∙ p)
