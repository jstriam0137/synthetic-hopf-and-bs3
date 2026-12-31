{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module R43HighData where

-- Data-valued induction for the admissible words used below.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Algebra.AbGroup.Base
open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙)
open import SteenrodCoefficient using (module Window)
open import SuspendedProjectiveClass using (K)
open import AdamsTerms using (H)
import SteenrodDataInduction

module Degree56From51 where
  module A = Window 50 5
  module D = SteenrodDataInduction.In 50 5 (45 , refl) ((tt , refl , refl) , (tt , refl , refl) , tt)
  module F = AbGroupStr (snd (H (K 51) 56))
  module For (P : fst (H (K 51) 56) → Type) (z : P F.0g)
      (plus : (x y : fst (H (K 51) 56)) → P x → P y → P (x F.+ y)) where
    module L = D.For P z plus
    abstract
      induce : P ∣ (Sq⁺∙ 52 4 ∘∙ (Sq⁺∙ 51 1 ∘∙ (idfun∙ (K 51)))) ∣₂ →
        P ∣ (Sq⁺∙ 51 5 ∘∙ (idfun∙ (K 51))) ∣₂ →
        (x : fst (H (K 51) 56)) → P x
      induce a41 a5 = L.induce
        (subst P (sym (sym (A.on-point (4 ∷ 1 ∷ []) refl) ∙ transportRefl ∣ (Sq⁺∙ 52 4 ∘∙ (Sq⁺∙ 51 1 ∘∙ (idfun∙ (K 51)))) ∣₂)) a41 ,
         subst P (sym (sym (A.on-point (5 ∷ []) refl) ∙ transportRefl ∣ (Sq⁺∙ 51 5 ∘∙ (idfun∙ (K 51))) ∣₂)) a5 , tt)

module Degree57From51 where
  module A = Window 50 6
  module D = SteenrodDataInduction.In 50 6 (44 , refl) ((tt , refl , refl) , (tt , refl , refl) , (tt , refl , refl) , tt)
  module F = AbGroupStr (snd (H (K 51) 57))
  module For (P : fst (H (K 51) 57) → Type) (z : P F.0g)
      (plus : (x y : fst (H (K 51) 57)) → P x → P y → P (x F.+ y)) where
    module L = D.For P z plus
    abstract
      induce : P ∣ (Sq⁺∙ 53 4 ∘∙ (Sq⁺∙ 51 2 ∘∙ (idfun∙ (K 51)))) ∣₂ →
        P ∣ (Sq⁺∙ 52 5 ∘∙ (Sq⁺∙ 51 1 ∘∙ (idfun∙ (K 51)))) ∣₂ →
        P ∣ (Sq⁺∙ 51 6 ∘∙ (idfun∙ (K 51))) ∣₂ →
        (x : fst (H (K 51) 57)) → P x
      induce a42 a51 a6 = L.induce
        (subst P (sym (sym (A.on-point (4 ∷ 2 ∷ []) refl) ∙ transportRefl ∣ (Sq⁺∙ 53 4 ∘∙ (Sq⁺∙ 51 2 ∘∙ (idfun∙ (K 51)))) ∣₂)) a42 ,
         subst P (sym (sym (A.on-point (5 ∷ 1 ∷ []) refl) ∙ transportRefl ∣ (Sq⁺∙ 52 5 ∘∙ (Sq⁺∙ 51 1 ∘∙ (idfun∙ (K 51)))) ∣₂)) a51 ,
         subst P (sym (sym (A.on-point (6 ∷ []) refl) ∙ transportRefl ∣ (Sq⁺∙ 51 6 ∘∙ (idfun∙ (K 51))) ∣₂)) a6 , tt)

module Degree60From51 where
  module A = Window 50 9
  module D = SteenrodDataInduction.In 50 9 (41 , refl) ((tt , refl , refl) , (tt , refl , refl) , (tt , refl , refl) , (tt , refl , refl) , (tt , refl , refl) , tt)
  module F = AbGroupStr (snd (H (K 51) 60))
  module For (P : fst (H (K 51) 60) → Type) (z : P F.0g)
      (plus : (x y : fst (H (K 51) 60)) → P x → P y → P (x F.+ y)) where
    module L = D.For P z plus
    abstract
      induce : P ∣ (Sq⁺∙ 54 6 ∘∙ (Sq⁺∙ 52 2 ∘∙ (Sq⁺∙ 51 1 ∘∙ (idfun∙ (K 51))))) ∣₂ →
        P ∣ (Sq⁺∙ 54 6 ∘∙ (Sq⁺∙ 51 3 ∘∙ (idfun∙ (K 51)))) ∣₂ →
        P ∣ (Sq⁺∙ 53 7 ∘∙ (Sq⁺∙ 51 2 ∘∙ (idfun∙ (K 51)))) ∣₂ →
        P ∣ (Sq⁺∙ 52 8 ∘∙ (Sq⁺∙ 51 1 ∘∙ (idfun∙ (K 51)))) ∣₂ →
        P ∣ (Sq⁺∙ 51 9 ∘∙ (idfun∙ (K 51))) ∣₂ →
        (x : fst (H (K 51) 60)) → P x
      induce a621 a63 a72 a81 a9 = L.induce
        (subst P (sym (sym (A.on-point (6 ∷ 2 ∷ 1 ∷ []) refl) ∙ transportRefl ∣ (Sq⁺∙ 54 6 ∘∙ (Sq⁺∙ 52 2 ∘∙ (Sq⁺∙ 51 1 ∘∙ (idfun∙ (K 51))))) ∣₂)) a621 ,
         subst P (sym (sym (A.on-point (6 ∷ 3 ∷ []) refl) ∙ transportRefl ∣ (Sq⁺∙ 54 6 ∘∙ (Sq⁺∙ 51 3 ∘∙ (idfun∙ (K 51)))) ∣₂)) a63 ,
         subst P (sym (sym (A.on-point (7 ∷ 2 ∷ []) refl) ∙ transportRefl ∣ (Sq⁺∙ 53 7 ∘∙ (Sq⁺∙ 51 2 ∘∙ (idfun∙ (K 51)))) ∣₂)) a72 ,
         subst P (sym (sym (A.on-point (8 ∷ 1 ∷ []) refl) ∙ transportRefl ∣ (Sq⁺∙ 52 8 ∘∙ (Sq⁺∙ 51 1 ∘∙ (idfun∙ (K 51)))) ∣₂)) a81 ,
         subst P (sym (sym (A.on-point (9 ∷ []) refl) ∙ transportRefl ∣ (Sq⁺∙ 51 9 ∘∙ (idfun∙ (K 51))) ∣₂)) a9 , tt)

module Degree60From53 where
  module A = Window 52 7
  module D = SteenrodDataInduction.In 52 7 (45 , refl) ((tt , refl , refl) , (tt , refl , refl) , (tt , refl , refl) , (tt , refl , refl) , tt)
  module F = AbGroupStr (snd (H (K 53) 60))
  module For (P : fst (H (K 53) 60) → Type) (z : P F.0g)
      (plus : (x y : fst (H (K 53) 60)) → P x → P y → P (x F.+ y)) where
    module L = D.For P z plus
    abstract
      induce : P ∣ (Sq⁺∙ 56 4 ∘∙ (Sq⁺∙ 54 2 ∘∙ (Sq⁺∙ 53 1 ∘∙ (idfun∙ (K 53))))) ∣₂ →
        P ∣ (Sq⁺∙ 55 5 ∘∙ (Sq⁺∙ 53 2 ∘∙ (idfun∙ (K 53)))) ∣₂ →
        P ∣ (Sq⁺∙ 54 6 ∘∙ (Sq⁺∙ 53 1 ∘∙ (idfun∙ (K 53)))) ∣₂ →
        P ∣ (Sq⁺∙ 53 7 ∘∙ (idfun∙ (K 53))) ∣₂ →
        (x : fst (H (K 53) 60)) → P x
      induce a421 a52 a61 a7 = L.induce
        (subst P (sym (sym (A.on-point (4 ∷ 2 ∷ 1 ∷ []) refl) ∙ transportRefl ∣ (Sq⁺∙ 56 4 ∘∙ (Sq⁺∙ 54 2 ∘∙ (Sq⁺∙ 53 1 ∘∙ (idfun∙ (K 53))))) ∣₂)) a421 ,
         subst P (sym (sym (A.on-point (5 ∷ 2 ∷ []) refl) ∙ transportRefl ∣ (Sq⁺∙ 55 5 ∘∙ (Sq⁺∙ 53 2 ∘∙ (idfun∙ (K 53)))) ∣₂)) a52 ,
         subst P (sym (sym (A.on-point (6 ∷ 1 ∷ []) refl) ∙ transportRefl ∣ (Sq⁺∙ 54 6 ∘∙ (Sq⁺∙ 53 1 ∘∙ (idfun∙ (K 53)))) ∣₂)) a61 ,
         subst P (sym (sym (A.on-point (7 ∷ []) refl) ∙ transportRefl ∣ (Sq⁺∙ 53 7 ∘∙ (idfun∙ (K 53))) ∣₂)) a7 , tt)

module Degree60From55 where
  module A = Window 54 5
  module D = SteenrodDataInduction.In 54 5 (49 , refl) ((tt , refl , refl) , (tt , refl , refl) , tt)
  module F = AbGroupStr (snd (H (K 55) 60))
  module For (P : fst (H (K 55) 60) → Type) (z : P F.0g)
      (plus : (x y : fst (H (K 55) 60)) → P x → P y → P (x F.+ y)) where
    module L = D.For P z plus
    abstract
      induce : P ∣ (Sq⁺∙ 56 4 ∘∙ (Sq⁺∙ 55 1 ∘∙ (idfun∙ (K 55)))) ∣₂ →
        P ∣ (Sq⁺∙ 55 5 ∘∙ (idfun∙ (K 55))) ∣₂ →
        (x : fst (H (K 55) 60)) → P x
      induce a41 a5 = L.induce
        (subst P (sym (sym (A.on-point (4 ∷ 1 ∷ []) refl) ∙ transportRefl ∣ (Sq⁺∙ 56 4 ∘∙ (Sq⁺∙ 55 1 ∘∙ (idfun∙ (K 55)))) ∣₂)) a41 ,
         subst P (sym (sym (A.on-point (5 ∷ []) refl) ∙ transportRefl ∣ (Sq⁺∙ 55 5 ∘∙ (idfun∙ (K 55))) ∣₂)) a5 , tt)

module Degree60From59 where
  module A = Window 58 1
  module D = SteenrodDataInduction.In 58 1 (57 , refl) ((tt , refl , refl) , tt)
  module F = AbGroupStr (snd (H (K 59) 60))
  module For (P : fst (H (K 59) 60) → Type) (z : P F.0g)
      (plus : (x y : fst (H (K 59) 60)) → P x → P y → P (x F.+ y)) where
    module L = D.For P z plus
    abstract
      induce : P ∣ (Sq⁺∙ 59 1 ∘∙ (idfun∙ (K 59))) ∣₂ →
        (x : fst (H (K 59) 60)) → P x
      induce a1 = L.induce
        (subst P (sym (sym (A.on-point (1 ∷ []) refl) ∙ transportRefl ∣ (Sq⁺∙ 59 1 ∘∙ (idfun∙ (K 59))) ∣₂)) a1 , tt)
