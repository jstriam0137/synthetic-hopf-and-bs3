{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.BoundedAdmissibleCandidates where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order hiding (lt; eq)
open import Cubical.Data.List.Base using (List; []; _∷_; _++_; length; map)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (yes; no)
import HopfInvariantOne.Algebra.AdmissibleWords as W
import HopfInvariantOne.Algebra.AdmissibleEnumeration as Enumeration

data Member (w : W.Word) : List W.Word → Type₀ where
  here : ∀ {xs} → Member w (w ∷ xs)
  next : ∀ {v xs} → Member w xs → Member w (v ∷ xs)

private
  left : ∀ {w xs} ys → Member w xs → Member w (xs ++ ys)
  left ys here = here
  left ys (next h) = next (left ys h)
  right : ∀ {w ys} xs → Member w ys → Member w (xs ++ ys)
  right [] h = h
  right (x ∷ xs) h = next (right xs h)
  prefix : ∀ a {w xs} → Member w xs → Member (a ∷ w) (map (a ∷_) xs)
  prefix a here = here
  prefix a (next h) = next (prefix a h)
  collect : ℕ → (ℕ → List W.Word) → List W.Word
  collect zero f = []
  collect (suc n) f = f 0 ++ collect n (λ j → f (suc j))
  choose : ∀ {w} n f j → j < n → Member w (f j) → Member w (collect n f)
  choose zero f j small h = Empty.rec (¬-<-zero small)
  choose (suc n) f zero small h = left _ h
  choose (suc n) f (suc j) small h = right (f 0) (choose n (λ j → f (suc j)) j (pred-≤-pred small) h)
  branch : (a cap : ℕ) → List W.Word → List W.Word
  branch a cap xs with ≤Dec (a + a) cap
  ... | yes _ = map (a ∷_) xs
  ... | no _ = []
  enters : ∀ a cap {w xs} → a + a ≤ cap → Member w xs → Member (a ∷ w) (branch a cap xs)
  enters a cap le h with ≤Dec (a + a) cap
  ... | yes _ = prefix a h
  ... | no bad = Empty.rec (bad le)

candidates : ℕ → ℕ → ℕ → List W.Word
candidates fuel zero cap = [] ∷ []
candidates zero (suc d) cap = []
candidates (suc fuel) (suc d) cap = collect (suc d) λ j →
  branch (suc j) cap (candidates fuel (d ∸ j) (suc j))

private
  complete : ∀ fuel d cap w → length w ≤ fuel → W.degree w ≡ d → W.Admissible w → W.Fits cap w
    → Member w (candidates fuel d cap)
  complete fuel zero cap [] len de good fits = here
  complete fuel (suc d) cap [] len de good fits = Empty.rec (znots de)
  complete fuel d cap (zero ∷ w) len de good fits = Empty.rec (¬-<-zero (good .fst))
  complete fuel zero cap (suc a ∷ w) len de good fits = Empty.rec (snotz de)
  complete zero (suc d) cap (suc a ∷ w) len de good fits = Empty.rec (¬-<-zero len)
  complete (suc f) (suc d) cap (suc a ∷ w) len de good fits =
    choose (suc d) (λ j → branch (suc j) cap (candidates f (d ∸ j) (suc j))) a
      (subst (suc a ≤_) de ≤SumLeft) (enters (suc a) cap fits
      (complete f (d ∸ a) (suc a) w (pred-≤-pred len)
        (sym (∸+ (W.degree w) a) ∙ cong (_∸ a) (injSuc de)) (good .snd .snd) (good .snd .fst)))
  start : ∀ d w → W.degree w ≡ d → W.Fits (d + d) w
  start d [] p = tt
  start d (a ∷ w) p = ≤-+-≤ (subst (a ≤_) p ≤SumLeft) (subst (a ≤_) p ≤SumLeft)

enumerates : ∀ d w → W.Admissible w → W.degree w ≡ d → Member w (candidates d d (d + d))
enumerates d w admissible p = complete d d (d + d) w
  (subst (length w ≤_) p (Enumeration.length-bounded w admissible)) p admissible (start d w p)
