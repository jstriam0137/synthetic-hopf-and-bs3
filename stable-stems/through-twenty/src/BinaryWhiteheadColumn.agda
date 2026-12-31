{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module BinaryWhiteheadColumn where

-- A suspension with a cyclic binary attaching column. If a
-- distinguished lift has twice the period of its image, its
-- midpoint necessarily is the marked attaching map.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Sum as Sum using (_⊎_; inl; inr; isProp⊎)
open import Cubical.Data.Nat.Base using (ℕ) renaming (_·_ to _*_)
open import Cubical.Data.Int.Base using (pos)
import Cubical.Data.Empty
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv; GroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import ThreeByThree using (send; Period)
open import WhiteheadReadout using (module TwoCases)
open import StemThree.TwoPrimaryReadout using (multiply)
open IsGroupHom

module Test {G Y : Group₀} (E : GroupHom G Y) (w : fst G)
    (period : Period 2 G w) (killed : isInKer E w)
    (possible : (x : fst G) → isInKer E x →
      T.∥ (x ≡ GroupStr.1g (snd G)) ⊎ (x ≡ w) ∥₁) where
  private module A = GroupStr (snd G)
  abstract
    two : (x : fst G) → isInKer E x → Period 2 G x
    two x p = T.rec (A.is-set _ _) (Sum.rec
      (λ a → cong (pos 2 ℤ[ G ]·_) a ∙ rUnitℤ· G (pos 2))
      (λ a → cong (pos 2 ℤ[ G ]·_) a ∙ period)) (possible x p)

    kernel : ¬ (w ≡ A.1g) → (x : fst G) → isInKer E x → (x ≡ A.1g) ⊎ (x ≡ w)
    kernel h x p = T.rec (isProp⊎ (A.is-set _ _) (A.is-set _ _) (λ a b → h (sym b ∙ a)))
      (λ t → t) (possible x p)

  module At (m : ℕ) (s : fst G) (bound : Period m Y (fst E s)) where
    half = pos m ℤ[ G ]· s
    abstract
      zero : isInKer E half
      zero = homPresℤ· E s (pos m) ∙ bound

      doubled : Period (2 * m) G s
      doubled = multiply G s 2 m ∙ two half zero

      mark : ¬ (half ≡ A.1g) → half ≡ w
      mark nz = T.rec (A.is-set _ _) (Sum.rec (λ p → Cubical.Data.Empty.rec (nz p)) (λ p → p))
        (possible half zero)

      live : ¬ (half ≡ A.1g) → ¬ (w ≡ A.1g)
      live nz p = nz (mark nz ∙ p)

module Column {F G Y : Group₀} (e : GroupEquiv (ℤGroup/ 2) F)
  (d : GroupHom F G) (E : GroupHom G Y)
  (boundary : (v : fst F) → isInKer E (fst d v))
  (lift : (x : fst G) → isInKer E x → isInIm d x) where
  private
    module A = GroupStr (snd G)
    module V = TwoCases e

  w = fst d V.one
  abstract
    period : Period 2 G w
    period = send {n = 2} d V.one (Chart.period 1 F e V.one)

    possible : (x : fst G) → isInKer E x → T.∥ (x ≡ A.1g) ⊎ (x ≡ w) ∥₁
    possible x p = T.map (λ { (v , t) → Sum.rec
      (λ a → inl (sym t ∙ cong (fst d) a ∙ pres1 (snd d)))
      (λ a → inr (sym t ∙ cong (fst d) a)) (V.cases v) }) (lift x p)

  killed : isInKer E w
  killed = boundary V.one
  open Test E w period killed possible public
