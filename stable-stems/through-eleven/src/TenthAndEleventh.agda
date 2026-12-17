{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TenthAndEleventh where

private
  module SuspendedConePower where
    -- For a suspended attaching map, either factor can take the
    -- multiplier in the extension obstruction.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Univalence using (hPropExt)
    open import Cubical.Data.Nat using (ℕ; suc; zero)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.HITs.Sn using (S₊∙)
    import Cubical.HITs.Pushout as P
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
    open import Cubical.Homotopy.Group.Base using (π'Gr; 1π'; ∙Π; π'∘∙Hom)
    open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
    import Cubical.Algebra.Group.Base
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
    open import StemSeven.EtaPre using (module With)
    open import CellObstruction using (Extend; free; pointed; attach)

    module _ {Y : Pointed₀} {r : ℕ} (f : S₊∙ (suc r) →∙ Y) where
      times : ℕ → S₊∙ (suc r) →∙ Y
      times zero = const∙ _ _
      times (suc k) = ∙Π f (times k)

      abstract
        represents : (k : ℕ) → ∣ times k ∣₂ ≡ pos k ℤ[ π'Gr r Y ]· ∣ f ∣₂
        represents zero = refl
        represents (suc k) = cong (Cubical.Algebra.Group.Base.GroupStr._·_ (snd (π'Gr r Y)) ∣ f ∣₂)
          (represents k)

    module On {Y : Pointed₀} {m n : ℕ} (a : S₊∙ (suc m) →∙ S₊∙ (suc n))
      (t : S₊∙ (suc (suc n)) →∙ Y) (k : ℕ) where
      u = suspMap m a
      G = π'Gr (suc m) Y
      value = pos k ℤ[ G ]· ∣ t ∘∙ u ∣₂

      private
        abstract
          extension : (v : S₊∙ (suc (suc m)) →∙ S₊∙ (suc (suc n)))
            (s : S₊∙ (suc (suc n)) →∙ Y) → ∣ s ∘∙ v ∣₂ ≡ value →
            Extend (fst v) (fst s) ≡ (value ≡ 1π' (suc (suc m)))
          extension v s e = hPropExt T.squash₁ (ST.squash₂ _ _)
            (λ q → sym e ∙ pointed (s ∘∙ v) (T.map (λ { (g , r) → g (P.inl tt) ,
              funExt λ x → sym (r (fst v x)) ∙ sym (cong g (P.push x)) }) q))
            (λ p → attach (fst v) (fst s) (free (s ∘∙ v) (e ∙ p)))

      abstract
        on-map : Extend (fst u) (fst (times t k)) ≡ (value ≡ 1π' (suc (suc m)))
        on-map = extension u (times t k) (cong (fst (With.At.by a Y)) (represents t k)
          ∙ homPresℤ· (With.At.by a Y) ∣ t ∣₂ (pos k))

        on-cell : Extend (fst (times u k)) (fst t) ≡ (value ≡ 1π' (suc (suc m)))
        on-cell = extension (times u k) t (cong (fst (π'∘∙Hom (suc m) t)) (represents u k)
          ∙ homPresℤ· (π'∘∙Hom (suc m) t) ∣ u ∣₂ (pos k))

-- Unconditional charts at seven in the eleventh stem.
-- In stem ten, separation from both spherical values suffices.
open import Cubical.Foundations.Prelude
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Homotopy.Group.Base using (1π')
open import StableStems.Third using (generator)
open import StemSeven.JamesBoundary using (third-attaching)
open import CellObstruction using (Extend)
open SuspendedConePower using (times; module On)
open import FourthTest using (Survives)
import SevenPrimary
import EleventhTransfer
import TenthOdd
import ThirdCellTest

module Seven where
  open SevenPrimary public
module Transfer where
  open EleventhTransfer public
module ThirdCell where
  open ThirdCellTest public

open ThirdCellTest using (a; b; x; separate; null-action)

-- Two interchangeable extension problems. In the first the cone
-- is the sevenfold suspension of the quaternionic Hopf cone.
module Cone = On (generator 5) third-attaching 8

OverHopf = Extend (fst (generator 6)) (fst (times third-attaching 8))
OverEight = Extend (fst (times (generator 6) 8)) (fst third-attaching)

abstract
  hopf : OverHopf ≡ (a ≡ 1π' 14)
  hopf = Cone.on-map

  eight : OverEight ≡ (a ≡ 1π' 14)
  eight = Cone.on-cell

  extension : OverHopf → Survives
  extension p = null-action (transport hopf p)

module FromSeparation (one : ¬ (x ≡ a)) (two : ¬ (x ≡ b)) =
  TenthOdd.FromProduct (separate one two)

module FromExtension (p : OverHopf) = TenthOdd.FromProduct (extension p)
