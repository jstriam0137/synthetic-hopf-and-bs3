{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyConeOrbit where

-- For any fixed pair of compatible coextension tracks, the attainable values
-- are exactly the four primitive elements of the binary subgroup.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)

private module CyclicScalarOrbit where
  -- A degree taking one element to another and fixing a nonzero
  -- involution necessarily fixes every element of order at most two.
  open import Cubical.Data.Nat.Base using (ℕ; suc; zero)
  open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
  open import Cubical.Relation.Nullary using (¬_)
  import Cubical.Data.Empty as Empty
  open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
  open import Cubical.Algebra.Group.Morphisms using (GroupHom)

  module At (X Y : Group₀) (w : fst X) (v : fst Y) where
    private
      module A = GroupStr (snd X)
      module B = GroupStr (snd Y)
      scalar : ℕ → fst X → fst X
      scalar n x = pos n ℤ[ X ]· x
      low : ℕ → fst Y → fst Y
      low n y = pos n ℤ[ Y ]· y

    module With (live : ¬ (w ≡ A.1g)) (small : w A.· w ≡ A.1g) (twice : v B.· v ≡ B.1g) where
      private
        abstract
          parity : (n : ℕ) → ((scalar n w ≡ A.1g) × (low n v ≡ B.1g)) ⊎
            ((scalar n w ≡ w) × (low n v ≡ v))
          parity zero = inl (refl , refl)
          parity (suc n) with parity n
          ... | inl (p , q) = inr (cong (w A.·_) p ∙ A.·IdR _ , cong (v B.·_) q ∙ B.·IdR _)
          ... | inr (p , q) = inl (cong (w A.·_) p ∙ small , cong (v B.·_) q ∙ twice)

      abstract
        odd : (n : ℕ) → scalar n w ≡ w → low n v ≡ v
        odd n h with parity n
        ... | inl (p , _) = Empty.rec (live (sym h ∙ p))
        ... | inr (_ , q) = q

        orbit : (p : GroupHom X X) (x y : fst X) (n : ℕ) →
          fst p x ≡ w → fst p y ≡ w → scalar n y ≡ x → low n v ≡ v
        orbit p x y n e h t = odd n (cong (scalar n) (sym h) ∙ sym (homPresℤ· p y (pos n))
          ∙ cong (fst p) t ∙ e)

open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Data.Nat.Base using (ℕ)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
open import Cubical.Algebra.AbGroup.Base using (Group→AbGroup)
open import DyadicPowers using (module Op)
open import HigherStems.ScalarComposition using (degree)
import StableLeftPowers
open import StemSeven.Cyclic120 using (module Chart)
open import DyadicPowers using (dyadic)

open import KappaTowerFactor using (κ)
open import KappaNuSquare using (X; κν²; period; nonzero)
open import TwentyBinary using (K)
open import TwentyBinaryChart using (module P)
open import TwentyConeRepresentative using (module At; Track; S)
open import TwentyConeGenerator using (module Fixed; module Axis; Bracket; four)
import KappaNuStable
import TwentyConePeriods as Periods
open ST using (∣_∣₂)

private
  Y = π'Gr 59 S
  module D = DyadicPowers.At (Group→AbGroup X (π'-comm 64 {A = S}))
  scalar : ℕ → fst X → fst X
  scalar n x = pos n ℤ[ X ]· x
  low : ℕ → fst Y → fst Y
  low n y = pos n ℤ[ Y ]· y

  module O = CyclicScalarOrbit.At.With X Y κν² κ nonzero period (KappaNuStable.two κ)

  abstract
    act : (n : ℕ) (u : S₊∙ 60 →∙ S) → ∣ degree 45 n ∘∙ u ∣₂ ≡ low n ∣ u ∣₂
    act = StableLeftPowers.At.scale 14 30

    point : (n : ℕ) (v : S₊∙ 66 →∙ S) → ∣ degree 45 n ∘∙ v ∣₂ ≡ scalar n ∣ v ∣₂
    point = StableLeftPowers.At.scale 20 24

module On (r : Track) (q : At.M.Right r) where
  open Fixed r q
  Family : fst X → Type₀
  Family x = T.∥ Σ[ b ∈ (A.D →∙ S) ] Valid b × (value b ≡ x) ∥₁

  module AtPoint (u : Witness) where
    b = fst u
    y = value b
    module V = Axis y (snd (snd u)) (Periods.On.eight r b q)
    module C = Chart 7 K (fst V.chart)
    module B = A.Along b
    abstract
      obtain : (x : fst X) → dyadic X 2 x ≡ κν² → Family x
      obtain x e = T.∣ degree 45 n ∘∙ b , cong ∣_∣₂ (B.Post.restrict (degree 45 n))
        ∙ act n B.bottom ∙ cong (low n) (fst (snd u)) ∙ O.orbit (D.mul 2) x y n e V.multiple t ,
        cong ∣_∣₂ (B.Post.evaluate (degree 45 n) q) ∙ point n (B.value q) ∙ t ∣₁
        where
        n : ℕ
        n = fst (invEq (fst (fst V.chart)) (fst P.binary x))
        t : scalar n y ≡ x
        t = cong (scalar n) (sym V.generator) ∙ sym (homPresℤ· P.put C.generator (pos n))
          ∙ cong (fst P.put) (C.generates (fst P.binary x))
          ∙ P.read x T.∣ 3 , cong (Op.twice X) e ∙ period ∣₁

  abstract
    exact : (x : fst X) → Family x ≡ (dyadic X 2 x ≡ κν²)
    exact x = hPropExt T.squash₁ (ST.squash₂ _ _)
      (T.rec (ST.squash₂ _ _) λ { (b , t , p) → cong (dyadic X 2) (sym p) ∙ fourth-power b t })
      (λ p → T.rec T.squash₁ (λ u → AtPoint.obtain u x p) exists)

abstract
  exact : (x : fst X) → Bracket x ≡ (dyadic X 2 x ≡ κν²)
  exact x = hPropExt T.squash₁ (ST.squash₂ _ _) (four x) λ p →
    T.rec T.squash₁ (λ { (y , m) → T.rec T.squash₁ (λ { (r , n) → T.rec T.squash₁
      (λ { (_ , q , _ , _) → T.map (λ { (b , t , e) → r , T.∣ b , q , t , e ∣₁ })
        (transport (sym (On.exact r q x)) p) }) n }) m }) TwentyConeGenerator.exists
