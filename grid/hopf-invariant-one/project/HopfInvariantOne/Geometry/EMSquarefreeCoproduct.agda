{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.EMSquarefreeCoproduct where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Sigma using (_×_)
import Cubical.Data.Vec.Base as V
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomGr; coHomFun; _+ₕ_)
open import Cubical.Cohomology.EilenbergMacLane.CupProduct using (1ₕ)
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Algebra.ExteriorSquarefreeBasis using (Mask)
open import HopfInvariantOne.Algebra.PrimitiveBinaryCobarTable using (weight)
open import HopfInvariantOne.SteenrodSource.CupArithmetic using (mul-distrib-right; mul-distrib-left)
import HopfInvariantOne.SteenrodSource.CohomologyCartan as C
import HopfInvariantOne.Geometry.EMAdmissiblePrimitive as Gens

-- A selected binary factor chooses exactly one of the two outputs.
Choice : {l : ℕ} → Mask l → Type₀
Choice {zero} tt = Unit
Choice {suc l} (false , m) = Choice m
Choice {suc l} (true , m) = Bool × Choice m
sum : {l : ℕ} (m : Mask l) (G : AbGroup ℓ-zero) → (Choice m → G .fst) → G .fst
sum {zero} tt G f = f tt
sum {suc l} (false , m) G f = sum m G f
sum {suc l} (true , m) G f = AbGroupStr._+_ (G .snd) (sum m G (λ t → f (false , t))) (sum m G (λ t → f (true , t)))
sum-hom : {l : ℕ} (m : Mask l) {G H : AbGroup ℓ-zero} (h : AbGroupHom G H) (f : Choice m → G .fst) →
  h .fst (sum m G f) ≡ sum m H (λ t → h .fst (f t))
sum-hom {zero} tt h f = refl
sum-hom {suc l} (false , m) h f = sum-hom m h f
sum-hom {suc l} (true , m) {G} {H} h f = IsGroupHom.pres· (h .snd) (sum m G (λ t → f (false , t))) (sum m G (λ t → f (true , t)))
  ∙ cong₂ (AbGroupStr._+_ (H .snd)) (sum-hom m h (λ t → f (false , t))) (sum-hom m h (λ t → f (true , t)))

module On (X : Type₀) where
  H : ℕ → Type₀
  H = λ d → coHom d ℤ/2 X
  Gr : ℕ → AbGroup ℓ-zero
  Gr = λ d → coHomGr d ℤ/2 X
  family : {l : ℕ} → V.Vec ℕ l → Type₀
  family V.[] = Unit
  family (p V.∷ ps) = H p × family ps
  cup : (p q : ℕ) → H p → H q → H (p + q)
  cup = C.Construction.cupH⁺ X
  one : H 0
  one = 1ₕ {G'' = ℤ/2Ring} {A = X}
  product : {l : ℕ} (ks : V.Vec ℕ l) → family ks → (m : Mask l) → H (weight ks m)
  product V.[] v tt = one
  product (p V.∷ ks) v (false , m) = product ks (v .snd) m
  product (p V.∷ ks) v (true , m) = cup p (weight ks m) (v .fst) (product ks (v .snd) m)
  fixed : (p q : ℕ) → H p → AbGroupHom (Gr q) (Gr (p + q))
  fixed p q u = cup p q u , makeIsGroupHom (law u)
    where
    law : (u : H p) (v w : H q) → cup p q u (v +ₕ w) ≡ cup p q u v +ₕ cup p q u w
    law = ST.elim3 (λ _ _ _ → ST.isSetPathImplicit) λ f g h → cong ST.∣_∣₂ (funExt λ x → mul-distrib-left p q (f x) (g x) (h x))
  split : (p q : ℕ) (u v : H p) (w : H q) → cup p q (u +ₕ v) w ≡ cup p q u w +ₕ cup p q v w
  split p q = ST.elim3 (λ _ _ _ → ST.isSetPathImplicit) λ f g h → cong ST.∣_∣₂ (funExt λ x → mul-distrib-right p q (f x) (g x) (h x))

module At (n : ℕ) where
  module G = Gens.At n using (X; add; Primitive; module U)
  module S = On G.X
  module T = On (G.X × G.X)
  primitive-family : {l : ℕ} (ks : V.Vec ℕ l) → S.family ks → Type₀
  primitive-family V.[] v = Unit
  primitive-family (k V.∷ ks) (v , vs) = G.Primitive (k , v) × primitive-family ks vs
  side : Bool → G.X × G.X → G.X
  side false = fst
  side true = snd
  assigned : {l : ℕ} (ks : V.Vec ℕ l) (v : S.family ks) (m : Mask l) → Choice m → T.H (weight ks m)
  assigned V.[] v tt t = T.one
  assigned (k V.∷ ks) v (false , m) t = assigned ks (v .snd) m t
  assigned (k V.∷ ks) v (true , m) (b , t) = T.cup k (weight ks m) (coHomFun k (side b) (v .fst)) (assigned ks (v .snd) m t)
  abstract
    coproduct : {l : ℕ} (ks : V.Vec ℕ l) (v : S.family ks) → primitive-family ks v → (m : Mask l) →
      coHomFun (weight ks m) G.add (S.product ks v m) ≡ sum m (T.Gr (weight ks m)) (assigned ks v m)
    coproduct V.[] v law tt = refl
    coproduct (k V.∷ ks) v law (false , m) = coproduct ks (v .snd) (law .snd) m
    coproduct (k V.∷ ks) v law (true , m) = natural (v .fst) (S.product ks (v .snd) m)
      ∙ cong₂ (T.cup k q) (law .fst) (coproduct ks (v .snd) (law .snd) m)
      ∙ T.split k q left right (sum m (T.Gr q) terms)
      ∙ cong₂ _+ₕ_ (sum-hom m (T.fixed k q left) terms) (sum-hom m (T.fixed k q right) terms)
      where
      q : ℕ
      q = weight ks m
      left right : T.H k
      left = coHomFun {G = ℤ/2} k fst (v .fst)
      right = coHomFun {G = ℤ/2} k snd (v .fst)
      terms : Choice m → T.H q
      terms = assigned ks (v .snd) m
      natural : (x : S.H k) (y : S.H q) → coHomFun (k + q) G.add (S.cup k q x y) ≡ T.cup k q (coHomFun k G.add x) (coHomFun q G.add y)
      natural = ST.elim2 (λ _ _ → ST.isSetPathImplicit) λ _ _ → refl
