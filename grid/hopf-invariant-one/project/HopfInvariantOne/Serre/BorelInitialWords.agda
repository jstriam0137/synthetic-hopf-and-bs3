{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Serre.BorelInitialWords where

-- At E2 a model word splits uniquely into its polynomial bottom-axis
-- word and its squarefree left-axis word. This is a degreewise
-- bijection of the actual bases, not a Künneth assumption.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; zero; suc; snotz; isSetℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Data.List using (List; []; _∷_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Bool using (Bool; true; false)
import Cubical.Data.Empty as Empty
import HopfInvariantOne.Serre.BorelModelSequence as M
import HopfInvariantOne.Serre.BorelModelBasis as V
import HopfInvariantOne.Serre.BorelTensorDegrees as Gr
open import HopfInvariantOne.Serre.BorelGrading using (Grading)

Word : List ℕ → Type₀
Word as = Grading.Ix (Gr.grade 0 as)
coord : ∀ as → Word as → M.NN
coord = M.coord 0
bottom left : ∀ as → Word as → Word as
bottom [] tt = tt
bottom (a ∷ as) ((m , b) , z) = (m , false) , bottom as z
left [] tt = tt
left (a ∷ as) ((m , b) , z) = (0 , b) , left as z
merge : ∀ as → Word as → Word as → Word as
merge [] tt tt = tt
merge (a ∷ as) ((m , b) , x) ((l , c) , y) = (m , c) , merge as x y

bottom-degree : ∀ as z → coord as (bottom as z) ≡ (coord as z .fst , 0)
bottom-degree [] tt = refl
bottom-degree (a ∷ as) ((m , false) , z) = cong (M.add (M.atom 0 a (suc a) (m , false))) (bottom-degree as z)
bottom-degree (a ∷ as) ((m , true) , z) = cong (M.add (M.atom 0 a (suc a) (m , false))) (bottom-degree as z)
left-degree : ∀ as z → coord as (left as z) ≡ (0 , coord as z .snd)
left-degree [] tt = refl
left-degree (a ∷ as) ((m , false) , z) = cong (M.add (0 , 0)) (left-degree as z)
left-degree (a ∷ as) ((m , true) , z) = cong (M.add (0 , suc a)) (left-degree as z)

merge-degree : ∀ as x y → coord as (merge as x y) ≡ (coord as x .fst , coord as y .snd)
merge-degree [] tt tt = refl
merge-degree (a ∷ as) ((m , false) , x) ((l , false) , y) = cong (M.add (M.atom 0 a (suc a) (m , false))) (merge-degree as x y)
merge-degree (a ∷ as) ((m , false) , x) ((l , true) , y) = cong (M.add (M.atom 0 a (suc a) (m , true))) (merge-degree as x y)
merge-degree (a ∷ as) ((m , true) , x) ((l , false) , y) = cong (M.add (M.atom 0 a (suc a) (m , false))) (merge-degree as x y)
merge-degree (a ∷ as) ((m , true) , x) ((l , true) , y) = cong (M.add (M.atom 0 a (suc a) (m , true))) (merge-degree as x y)
merge-split : ∀ as z → merge as (bottom as z) (left as z) ≡ z
merge-split [] tt = refl
merge-split (a ∷ as) (h , z) = cong (h ,_) (merge-split as z)
bottom-merge : ∀ as x y → bottom as (merge as x y) ≡ bottom as x
bottom-merge [] tt tt = refl
bottom-merge (a ∷ as) ((m , b) , x) (h , y) = cong ((m , false) ,_) (bottom-merge as x y)
left-merge : ∀ as x y → left as (merge as x y) ≡ left as y
left-merge [] tt tt = refl
left-merge (a ∷ as) (h , x) ((m , b) , y) = cong ((0 , b) ,_) (left-merge as x y)

bottom-fixed : ∀ as z → coord as z .snd ≡ 0 → bottom as z ≡ z
bottom-fixed [] tt p = refl
bottom-fixed (a ∷ as) ((m , false) , z) p = cong ((m , false) ,_) (bottom-fixed as z p)
bottom-fixed (a ∷ as) ((m , true) , z) p = Empty.rec (snotz p)
left-fixed : ∀ as z → coord as z .fst ≡ 0 → left as z ≡ z
left-fixed [] tt p = refl
left-fixed (a ∷ as) ((zero , false) , z) p = cong ((0 , false) ,_) (left-fixed as z p)
left-fixed (a ∷ as) ((zero , true) , z) p = cong ((0 , true) ,_) (left-fixed as z p)
left-fixed (a ∷ as) ((suc m , false) , z) p = Empty.rec (snotz p)
left-fixed (a ∷ as) ((suc m , true) , z) p = Empty.rec (snotz p)

module At (as : List ℕ) (p q : ℕ) where
  Index = V.At.Index 0 as
  Axes = Index (p , 0) × Index (0 , q)
  product : Axes → Index (p , q)
  product (x , y) = merge as (x .fst) (y .fst) , merge-degree as (x .fst) (y .fst) ∙ ΣPathP (cong fst (x .snd) , cong snd (y .snd))
  factor : Index (p , q) → Axes
  factor z = (bottom as (z .fst) , bottom-degree as (z .fst) ∙ cong (_, 0) (cong fst (z .snd))) ,
    (left as (z .fst) , left-degree as (z .fst) ∙ cong (0 ,_) (cong snd (z .snd)))
  private
    index≡ : ∀ {c} {x y : Index c} → x .fst ≡ y .fst → x ≡ y
    index≡ = Σ≡Prop (λ _ → isSet× isSetℕ isSetℕ _ _)
  coordinates : Axes ≃ Index (p , q)
  coordinates = isoToEquiv (iso product factor (λ z → index≡ (merge-split as (z .fst))) λ { (x , y) →
    ΣPathP (index≡ (bottom-merge as (x .fst) (y .fst) ∙ bottom-fixed as (x .fst) (cong snd (x .snd))) ,
            index≡ (left-merge as (x .fst) (y .fst) ∙ left-fixed as (y .fst) (cong fst (y .snd)))) })
