{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ShuffleWords where

-- Path identities for substituting a factorization in a Toda word.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (Square→compPath)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Susp using (Susp∙; north; south; merid)
import HigherStems.TodaNullVariation as Variation

module Right {Y P D : Pointed₀} (j : Y →∙ P) (u : P →∙ D) (n : Y →∙ D) (F : n ≡ u ∘∙ j) where
  abstract
    move : {x : typ Y} (v : x ≡ pt Y) →
      (λ i → fst (F i) x) ∙ cong (fst u) (cong (fst j) v ∙ snd j) ∙ snd u
       ≡ cong (fst n) v ∙ snd n
    move {x} v = cong ((λ i → fst (F i) x) ∙_)
      (cong (_∙ snd u) (cong-∙ (fst u) (cong (fst j) v) (snd j))
        ∙ sym (assoc _ _ _))
      ∙ Square→compPath (λ i → cong (fst (F i)) v ∙ snd (F i))
      ∙ sym (rUnit _)

    splice : {x : typ D} {a b : typ Y} (s : x ≡ pt D)
      (w : x ≡ fst n b) (d : x ≡ fst n a) (v : a ≡ pt Y) (e : a ≡ b) →
      w ≡ d ∙ cong (fst n) e →
      sym s ∙ d ∙ cong (fst n) v ∙ snd n ≡
      sym (sym (λ i → fst (F i) b) ∙ sym w ∙ s)
         ∙ cong (fst u) (cong (fst j) (sym e ∙ v) ∙ snd j) ∙ snd u
    splice {b = b} s w d v e agree = sym (
      cong (_∙ r) (symDistr (sym z) (sym w ∙ s)
        ∙ cong (_∙ z) (symDistr (sym w) s))
      ∙ sym (assoc _ z r)
      ∙ cong ((sym s ∙ w) ∙_) (move (sym e ∙ v))
      ∙ sym (assoc (sym s) w _)
      ∙ cong (sym s ∙_) (cong (_∙ _) agree
        ∙ sym (assoc d (cong (fst n) e) _)
        ∙ cong (d ∙_) (assoc _ _ _
          ∙ cong (_∙ snd n) (sym (cong-∙ (fst n) e (sym e ∙ v))
            ∙ cong (cong (fst n)) (assoc e (sym e) v
              ∙ cong (_∙ v) (rCancel e) ∙ sym (lUnit v))))))
      where
      z : fst n b ≡ fst u (fst j b)
      z i = fst (F i) b
      r : fst u (fst j b) ≡ pt D
      r = cong (fst u) (cong (fst j) (sym e ∙ v) ∙ snd j) ∙ snd u

module Read {X D : Pointed₀} where
  module L = Variation.Adjunct X D
  abstract
    loops : (a b : const∙ X D ≡ const∙ X D) →
      ((x : typ X) → Path (pt D ≡ pt D) (λ i → fst (a i) x) (λ i → fst (b i) x)) → L.map a ≡ L.map b
    loops a b t = ΣPathP (funExt eq , refl)
      where
      eq : (x : typ (Susp∙ (typ X))) → fst (L.map a) x ≡ fst (L.map b) x
      eq north = refl
      eq south = refl
      eq (merid x i) j = t x j i
