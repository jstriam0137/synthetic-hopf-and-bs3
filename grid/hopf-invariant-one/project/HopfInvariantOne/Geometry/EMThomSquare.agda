{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.EMThomSquare where

-- General-coefficient adaptation of the predecessor ThomSquare proof.
-- Original: grid/cubical-thom/supplement/HopfResearch/ThomSquare.agda,
-- jstriam0137/synthetic-hopf-and-bs3, commit
-- 76aa58c7d00c08356052c5f954afddee2de15074 (MIT; see Predecessor/LICENSE).
-- Here the Thom equivalence and cup product are those of the pinned
-- Cubical.Cohomology.EilenbergMacLane library, for an actual CommRing.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat
open import Cubical.Data.Unit
open import Cubical.HITs.Susp
open import Cubical.HITs.Sn
open import Cubical.HITs.Pushout
open import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.Properties
open import Cubical.Homotopy.EilenbergMacLane.CupProduct
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Ring
open import Cubical.Algebra.AbGroup
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Cohomology.EilenbergMacLane.Base
open import Cubical.Cohomology.EilenbergMacLane.Groups.Sn
open import Cubical.Cohomology.EilenbergMacLane.CupProduct
import Cubical.Cohomology.EilenbergMacLane.Gysin as Gysin
open import HopfInvariantOne.Predecessor.ThomSquare using (module FibreProduct)

open PlusBis

private
  variable
    ℓ ℓ' ℓ'' : Level

module Oriented (B : Pointed ℓ) (P : typ B → Type ℓ')
  (P* : P (pt B)) (connected : isConnected 2 (typ B))
  (R : CommRing ℓ'') (n : ℕ)
  (chart : (P (pt B) , P*) ≃∙ S₊∙ n)
  (c : (b : typ B) → Susp∙ (P b) →∙ EM∙ (CommRing→AbGroup R) (suc n))
  (c-pt : c (pt B) ≡ gen-HⁿSⁿ-raw (CommRing→Ring R) (suc n)
    ∘∙ ≃∙map (Gysin.Thom.Q≃ B P P* connected R n chart)) where

  private
    d = suc n
    RR = CommRing→AbGroup R
    ring = CommRing→Ring R

  module T = Gysin.Thom B P P* connected R
  module Φ = T.con n chart c c-pt

  ThomSpace = T.EP

  private
    fibre : (b : typ B) → Susp (P b) → ThomSpace
    fibre b s = T.FP→EP (inr (b , s))

    u : T.EP∙ →∙ EM∙ RR d
    u = Iso.fun (T.ι d) c

    on-fibre : (b : typ B) (s : Susp (P b)) → fst u (fibre b s) ≡ c b .fst s
    on-fibre b north = cong (λ z → z b .fst north) (Iso.ret (T.ι d) c)
    on-fibre b south = cong (λ z → z b .fst south) (Iso.ret (T.ι d) c)
    on-fibre b (merid a i) = cong (λ z → z b .fst (merid a i)) (Iso.ret (T.ι d) c)

    cup-pointed : (i : ℕ) (x : EM RR i) → EM∙ RR d →∙ EM∙ RR (i +' d)
    cup-pointed i x = (_⌣ₖ_ {G'' = ring} x) , ⌣ₖ-0ₖ {G'' = ring} i d x

  thomClass : coHom d RR ThomSpace
  thomClass = ∣ fst u ∣₂

  eulerClass : coHom d RR (typ B)
  eulerClass = ∣ (λ b → c b .fst south) ∣₂

  thom : (i : ℕ) → coHom i RR (typ B) → coHom (i +' d) RR ThomSpace
  thom i x = ST.map fst (Φ.ϕ i x)

  -- Positive-degree reduced and unreduced cohomology are equivalent.
  -- The forward function below is judgmentally the displayed thom map.
  thomEquiv : (i : ℕ) → AbGroupEquiv (coHomGr i RR (typ B))
    (coHomGr (i +' d) RR ThomSpace)
  thomEquiv zero = compGroupEquiv (Φ.ϕGrEquiv zero)
    (invGroupEquiv (coHom≅coHomRed n RR T.EP∙))
  thomEquiv (suc i) = compGroupEquiv (Φ.ϕGrEquiv (suc i))
    (invGroupEquiv (coHom≅coHomRed (suc (i + n)) RR T.EP∙))

  thomEquiv-fun : (i : ℕ) → thomEquiv i .fst .fst ≡ thom i
  thomEquiv-fun zero = refl
  thomEquiv-fun (suc i) = refl

  restrict : (i : ℕ) → coHom i RR ThomSpace → coHom i RR (typ B)
  restrict i = ST.map (λ f b → f (inr b))

  restrict-thomClass : restrict d thomClass ≡ eulerClass
  restrict-thomClass = cong ∣_∣₂ (funExt λ b → on-fibre b south)

  module-law : (i : ℕ) (v : coHom i RR ThomSpace)
    → _⌣_ {G'' = ring} v thomClass ≡ thom i (restrict i v)
  module-law i = ST.elim (λ _ → isProp→isSet (squash₂ _ _)) λ f → cong ∣_∣₂
    (cong fst
      (sym (Iso.sec (T.ι (i +' d)) (pair f))
      ∙ cong (Iso.fun (T.ι (i +' d))) (funExt (section-eq f))))
    where
    pair : (ThomSpace → EM RR i) → T.EP∙ →∙ EM∙ RR (i +' d)
    pair f = (λ z → _⌣ₖ_ {G'' = ring} (f z) (u .fst z))
      , cong (_⌣ₖ_ {G'' = ring} (f (pt T.EP∙))) (u .snd)
        ∙ ⌣ₖ-0ₖ {G'' = ring} i d (f (pt T.EP∙))

    right : (f : ThomSpace → EM RR i) (b : typ B)
      → Susp∙ (P b) →∙ EM∙ RR (i +' d)
    right f b = (λ s → _⌣ₖ_ {G'' = ring} (f (inr b)) (c b .fst s))
      , cong (_⌣ₖ_ {G'' = ring} (f (inr b))) (c b .snd)
        ∙ ⌣ₖ-0ₖ {G'' = ring} i d (f (inr b))

    section-eq : (f : ThomSpace → EM RR i) (b : typ B)
      → Iso.inv (T.ι (i +' d)) (pair f) b ≡ right f b
    section-eq f b = →∙Homogeneous≡ (isHomogeneousEM _) (funExt go)
      where
      step : (s : Susp (P b))
        → _⌣ₖ_ {G'' = ring} (f (fibre b s)) (u .fst (fibre b s))
          ≡ _⌣ₖ_ {G'' = ring} (f (inr b)) (c b .fst s)
      step s = cong (_⌣ₖ_ {G'' = ring} (f (fibre b s))) (on-fibre b s)
        ∙ FibreProduct.slide (cup-pointed i) (λ s → f (fibre b s)) (c b) s

      go : (s : Susp (P b))
        → Iso.inv (T.ι (i +' d)) (pair f) b .fst s ≡ right f b .fst s
      go north = step north
      go south = step south
      go (merid a j) = step (merid a j)

  thom-square : _⌣_ {G'' = ring} thomClass thomClass ≡ thom d eulerClass
  thom-square = module-law d thomClass
    ∙ cong (thom d) restrict-thomClass

  thom-unit : thom zero (1ₕ {G'' = ring}) ≡ thomClass
  thom-unit = cong ∣_∣₂ (cong (λ z → fst (Iso.fun (T.ι d) z))
    (funExt λ b → →∙Homogeneous≡ (isHomogeneousEM _)
      (funExt λ s → 1ₖ-⌣ₖ {G'' = ring} d (c b .fst s))))
