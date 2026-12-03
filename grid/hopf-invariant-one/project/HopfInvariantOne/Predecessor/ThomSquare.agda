{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
-- Adapted from jstriam0137/synthetic-hopf-and-bs3
-- commit 76aa58c7d00c08356052c5f954afddee2de15074
-- original source: grid/cubical-thom/supplement/HopfResearch/ThomSquare.agda
-- MIT license: see LICENSE in this directory; original notices retained.
-- Changes: namespace/import relocation; original safe elaboration flags retained.
module HopfInvariantOne.Predecessor.ThomSquare where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.GroupoidLaws using (rCancel)
open import Cubical.Foundations.Isomorphism
open import Cubical.HITs.Susp.Base
open import Cubical.HITs.Pushout.Base
open import Cubical.HITs.PropositionalTruncation.Base
open import Cubical.HITs.SetTruncation as ST
open import Cubical.HITs.Sn.Base
open import Cubical.Data.Nat
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.Properties
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.RingStructure.CupProduct
open import Cubical.ZCohomology.Gysin using (module preThom; module Thom; genFunSpace)

open PlusBis

private
  variable
    ℓ ℓ' ℓ'' ℓ''' : Level

-- On a suspended fibre the left coefficient of a relative product can be
-- moved to the south pole. The north edge has to be independent of the
-- chosen meridian, which is precisely where pointedness on the right enters.
module FibreProduct {D : Type ℓ} {A : Type ℓ'} {B : Pointed ℓ''} {C : Pointed ℓ'''}
  (m : A → B →∙ C) (f : Susp D → A) (g : (Susp D , north) →∙ B) where

  private
    null : (x : A) → m x .fst (g .fst north) ≡ pt C
    null x = cong (m x .fst) (g .snd) ∙ m x .snd

    meridian : {x y : A} (p : x ≡ y) {z : typ B} (q : g .fst north ≡ z)
      → PathP (λ i → m (p i) .fst (q i) ≡ m y .fst (q i))
              (null x ∙ sym (null y)) refl
    meridian {x} p {z} q =
      J (λ y p → PathP (λ i → m (p i) .fst (q i) ≡ m y .fst (q i))
                       (null x ∙ sym (null y)) refl)
        (subst (λ h → PathP (λ i → m x .fst (q i) ≡ m x .fst (q i)) h refl)
               (sym (rCancel (null x))) (λ _ → refl)) p

  slide : (s : Susp D) → m (f s) .fst (g .fst s) ≡ m (f south) .fst (g .fst s)
  slide north = null (f north) ∙ sym (null (f south))
  slide south = refl
  slide (merid a i) = meridian (cong f (merid a)) (cong (fst g) (merid a)) i

module Oriented {ℓ} (B : Pointed ℓ) (P : typ B → Type₀)
  (connected : (x y : typ B) → ∥ x ≡ y ∥₁)
  (n : ℕ) (chart : Iso (Susp (P (pt B))) (S₊ n))
  (chart-pt : Iso.fun chart north ≡ pt (S₊∙ n))
  (c : (b : typ B) → (Susp (P b) , north) →∙ coHomK-ptd n)
  (c-pt : c (pt B) .fst ≡ λ x → genFunSpace n .fst (Iso.fun chart x)) where

  private
    module T = preThom B P
    module Φ = Thom B P connected n chart chart-pt c c-pt

  ThomSpace = T.Ẽ

  private
    fibre : (b : typ B) → Susp (P b) → ThomSpace
    fibre b s = T.funFE (inr (b , s))

    u : (ThomSpace , inl tt) →∙ coHomK-ptd n
    u = Iso.fun (T.ι n) c

    on-fibre : (b : typ B) (s : Susp (P b)) → fst u (fibre b s) ≡ c b .fst s
    on-fibre b north = cong (λ d → d b .fst north) (Iso.ret (T.ι n) c)
    on-fibre b south = cong (λ d → d b .fst south) (Iso.ret (T.ι n) c)
    on-fibre b (merid a i) = cong (λ d → d b .fst (merid a i)) (Iso.ret (T.ι n) c)

  thomClass : coHom n ThomSpace
  thomClass = ∣ fst u ∣₂

  eulerClass : coHom n (typ B)
  eulerClass = ∣ (λ b → c b .fst south) ∣₂

  thom : (i : ℕ) → coHom i (typ B) → coHom (i +' n) ThomSpace
  thom i x = ST.map fst (Φ.ϕ i .fst .fst x)

  restrict : (i : ℕ) → coHom i ThomSpace → coHom i (typ B)
  restrict i = ST.map (λ f b → f (inr b))

  module-law : (i : ℕ) (v : coHom i ThomSpace)
    → v ⌣ thomClass ≡ thom i (restrict i v)
  module-law i = ST.elim (λ _ → isProp→isSet (squash₂ _ _)) λ f → cong ∣_∣₂
    (cong fst
      (sym (Iso.sec (T.ι (i +' n)) (pair f))
      ∙ cong (Iso.fun (T.ι (i +' n))) (funExt (section-eq f))))
    where
    pair : (ThomSpace → coHomK i) → (ThomSpace , inl tt) →∙ coHomK-ptd (i +' n)
    pair f = (λ z → f z ⌣ₖ u .fst z) , ⌣ₖ∙ i n (f (inl tt)) .snd

    right : (f : ThomSpace → coHomK i) (b : typ B)
          → (Susp (P b) , north) →∙ coHomK-ptd (i +' n)
    right f b = (λ s → f (inr b) ⌣ₖ c b .fst s)
              , cong (f (inr b) ⌣ₖ_) (c b .snd) ∙ ⌣ₖ∙ i n (f (inr b)) .snd

    section-eq : (f : ThomSpace → coHomK i) (b : typ B)
      → Iso.inv (T.ι (i +' n)) (pair f) b ≡ right f b
    section-eq f b = →∙Homogeneous≡ (isHomogeneousKn _) (funExt go)
      where
      step : (s : Susp (P b)) → (f (fibre b s) ⌣ₖ u .fst (fibre b s))
                              ≡ (f (inr b) ⌣ₖ c b .fst s)
      step s = cong (f (fibre b s) ⌣ₖ_) (on-fibre b s)
             ∙ FibreProduct.slide (⌣ₖ∙ i n) (λ s → f (fibre b s)) (c b) s

      go : (s : Susp (P b)) → Iso.inv (T.ι (i +' n)) (pair f) b .fst s
                              ≡ right f b .fst s
      go north = step north
      go south = step south
      go (merid a j) = step (merid a j)

  thom-square : thomClass ⌣ thomClass ≡ thom n eulerClass
  thom-square = module-law n thomClass
              ∙ cong (thom n) (cong ∣_∣₂ (funExt λ b → on-fibre b south))

  thom-unit : thom zero ∣ (λ _ → pos 1) ∣₂ ≡ thomClass
  thom-unit = cong ∣_∣₂ (cong (λ d → fst (Iso.fun (T.ι n) d))
    (funExt λ b → →∙Homogeneous≡ (isHomogeneousKn _) (funExt λ s → rUnitₖ n _)))
