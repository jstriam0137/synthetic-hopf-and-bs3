{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module MarkedTripleRise where

-- Suspending a vanishing Toda representative retains all three
-- chosen homotopies, including a specified filling of the bracket.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp using (north; south; merid; suspFun∙; suspFunIdFun)
open import Cubical.Homotopy.Group.Base using (∙Π; -Π; ∙Π-lUnit; ∙Π-rCancel)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; isHom-suspMap)
import HigherStems.Toda as Triple
import TodaSuspension as Suspension

twice : (m : ℕ) → S₊∙ (suc m) →∙ S₊∙ (suc m)
twice m = ∙Π (idfun∙ _) (idfun∙ _)

abstract
  ordinary : {m : ℕ} {Y : Pointed₀} (f : S₊∙ (suc m) →∙ Y) →
    suspFun∙ (fst f) ≡ suspMap m f
  ordinary {Y = Y} f k .fst north = north
  ordinary {Y = Y} f k .fst south = merid (pt Y) (~ k)
  ordinary {Y = Y} f k .fst (merid a i) =
    compPath-filler (merid (fst f a)) (sym (merid (pt Y))) k i
  ordinary f k .snd = refl

  degree : (m : ℕ) → suspFun∙ (fst (twice m)) ≡ twice (suc m)
  degree m = ordinary (twice m) ∙ isHom-suspMap m (idfun∙ _) (idfun∙ _) ∙ cong₂ ∙Π e e
    where
    e : suspMap m (idfun∙ (S₊∙ (suc m))) ≡ idfun∙ _
    e = sym (ordinary (idfun∙ _)) ∙ ΣPathP (suspFunIdFun , refl)

  vanish : {m : ℕ} {Y : Pointed₀} {f : S₊∙ (suc m) →∙ Y} →
    f ≡ const∙ _ _ → suspMap m f ≡ const∙ _ _
  vanish {m} {Y} p = cong (suspMap m) p ∙ sym (ordinary (const∙ (S₊∙ (suc m)) Y))
    ∙ ΣPathP (funExt (λ { north → refl ; south → sym (merid (pt Y))
      ; (merid x i) → λ j → merid (pt Y) (i ∧ ~ j) }) , refl)

Filling : {A B C D : Pointed₀} (f : C →∙ D) (g : B →∙ C) (h : A →∙ B) → Type
Filling f g h = Σ[ p ∈ Triple.Bracket.LeftNull f g h ] Σ[ q ∈ Triple.Bracket.RightNull f g h ]
  (Triple.Bracket.representative f g h p q ≡ const∙ _ _)

module At {m n : ℕ} {Y : Pointed₀} (a : S₊∙ (suc m) →∙ Y)
  (h : S₊∙ (suc n) →∙ S₊∙ (suc m)) where
  private module T = Suspension.OnSphere a (twice m) h using (representative)

  abstract
    up : Filling a (twice m) h →
      Filling (suspFun∙ (fst a)) (twice (suc m)) (suspMap n h)
    up (p , q , t) = transport
      (λ i → Filling (suspFun∙ (fst a)) (degree m i) (ordinary h i))
      (_ , _ , T.representative p q ∙ cong -Π (vanish t)
       ∙ sym (∙Π-lUnit _) ∙ ∙Π-rCancel _)
