{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.FiniteExtensions.DicyclicPresentation where

-- Exact native subgroups and original axial/diagonal/common generators.
-- Generated finite proofs use only the three generic dicyclic rewrite laws.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; true; false; false≢true; isSetBool)
open import Cubical.Data.List using (List; []; _∷_)
open import Cubical.Data.Sigma
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import SyntheticGeometry.BS3.Octahedral.FiniteCheck using (fzero; fsuc)
import SyntheticGeometry.BS3.Octahedral.BinaryOctahedral as B
import SyntheticGeometry.BS3.Octahedral.Subgroups as S
import SyntheticGeometry.BS3.FiniteExtensions.GroupCalculus as C
import SyntheticGeometry.BS3.FiniteExtensions.PositivePresentation as P
import SyntheticGeometry.BS3.FiniteExtensions.DicyclicRules as R

axial edge-q : S.Q16 .fst
axial = B.a , refl
edge-q = B.u , refl
diagonal edge-d : S.Dic3 .fst
diagonal = B.d , refl
edge-d = B.u , refl

q-generator : Bool → S.Q16 .fst
q-generator true = axial
q-generator false = edge-q
q-spelling-raw : B.Form → List Bool
q-spelling-raw (fzero , fzero , fzero) = ([])
q-spelling-raw (fzero , fzero , (fsuc fzero)) = (true ∷ [])
q-spelling-raw (fzero , fzero , (fsuc (fsuc fzero))) = (true ∷ true ∷ [])
q-spelling-raw (fzero , fzero , (fsuc (fsuc (fsuc fzero)))) = (true ∷ true ∷ true ∷ [])
q-spelling-raw (fzero , fzero , (fsuc (fsuc (fsuc (fsuc fzero))))) = (true ∷ true ∷ true ∷ true ∷ [])
q-spelling-raw (fzero , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = (true ∷ true ∷ true ∷ true ∷ true ∷ [])
q-spelling-raw (fzero , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = (true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ [])
q-spelling-raw (fzero , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = (true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ [])
q-spelling-raw (fzero , (fsuc fzero) , fzero) = (false ∷ [])
q-spelling-raw (fzero , (fsuc fzero) , (fsuc fzero)) = (true ∷ false ∷ [])
q-spelling-raw (fzero , (fsuc fzero) , (fsuc (fsuc fzero))) = (true ∷ true ∷ false ∷ [])
q-spelling-raw (fzero , (fsuc fzero) , (fsuc (fsuc (fsuc fzero)))) = (true ∷ true ∷ true ∷ false ∷ [])
q-spelling-raw (fzero , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc fzero))))) = (true ∷ true ∷ true ∷ true ∷ false ∷ [])
q-spelling-raw (fzero , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = (true ∷ true ∷ true ∷ true ∷ true ∷ false ∷ [])
q-spelling-raw (fzero , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = (true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ false ∷ [])
q-spelling-raw (fzero , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = (true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ false ∷ [])
q-spelling-raw ((fsuc fzero) , fzero , fzero) = ([])
q-spelling-raw ((fsuc fzero) , fzero , (fsuc fzero)) = ([])
q-spelling-raw ((fsuc fzero) , fzero , (fsuc (fsuc fzero))) = ([])
q-spelling-raw ((fsuc fzero) , fzero , (fsuc (fsuc (fsuc fzero)))) = ([])
q-spelling-raw ((fsuc fzero) , fzero , (fsuc (fsuc (fsuc (fsuc fzero))))) = ([])
q-spelling-raw ((fsuc fzero) , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = ([])
q-spelling-raw ((fsuc fzero) , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = ([])
q-spelling-raw ((fsuc fzero) , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = ([])
q-spelling-raw ((fsuc fzero) , (fsuc fzero) , fzero) = ([])
q-spelling-raw ((fsuc fzero) , (fsuc fzero) , (fsuc fzero)) = ([])
q-spelling-raw ((fsuc fzero) , (fsuc fzero) , (fsuc (fsuc fzero))) = ([])
q-spelling-raw ((fsuc fzero) , (fsuc fzero) , (fsuc (fsuc (fsuc fzero)))) = ([])
q-spelling-raw ((fsuc fzero) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc fzero))))) = ([])
q-spelling-raw ((fsuc fzero) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = ([])
q-spelling-raw ((fsuc fzero) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = ([])
q-spelling-raw ((fsuc fzero) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = ([])
q-spelling-raw ((fsuc (fsuc fzero)) , fzero , fzero) = ([])
q-spelling-raw ((fsuc (fsuc fzero)) , fzero , (fsuc fzero)) = ([])
q-spelling-raw ((fsuc (fsuc fzero)) , fzero , (fsuc (fsuc fzero))) = ([])
q-spelling-raw ((fsuc (fsuc fzero)) , fzero , (fsuc (fsuc (fsuc fzero)))) = ([])
q-spelling-raw ((fsuc (fsuc fzero)) , fzero , (fsuc (fsuc (fsuc (fsuc fzero))))) = ([])
q-spelling-raw ((fsuc (fsuc fzero)) , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = ([])
q-spelling-raw ((fsuc (fsuc fzero)) , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = ([])
q-spelling-raw ((fsuc (fsuc fzero)) , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = ([])
q-spelling-raw ((fsuc (fsuc fzero)) , (fsuc fzero) , fzero) = ([])
q-spelling-raw ((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc fzero)) = ([])
q-spelling-raw ((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc (fsuc fzero))) = ([])
q-spelling-raw ((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc (fsuc (fsuc fzero)))) = ([])
q-spelling-raw ((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc fzero))))) = ([])
q-spelling-raw ((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = ([])
q-spelling-raw ((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = ([])
q-spelling-raw ((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = ([])
q-spelling : S.Q16 .fst → List Bool
q-spelling b = q-spelling-raw (b .fst)
module QuaternionWords = P.Presentation S.Q16 q-generator
q-represents : (b : S.Q16 .fst)
  → QuaternionWords.walk (GroupStr.1g (S.Q16 .snd)) (q-spelling b) ≡ b
q-represents ((fzero , fzero , fzero) , p) = Σ≡Prop (λ z → isSetBool (S.q16-member z) true) refl
q-represents ((fzero , fzero , (fsuc fzero)) , p) = Σ≡Prop (λ z → isSetBool (S.q16-member z) true) refl
q-represents ((fzero , fzero , (fsuc (fsuc fzero))) , p) = Σ≡Prop (λ z → isSetBool (S.q16-member z) true) refl
q-represents ((fzero , fzero , (fsuc (fsuc (fsuc fzero)))) , p) = Σ≡Prop (λ z → isSetBool (S.q16-member z) true) refl
q-represents ((fzero , fzero , (fsuc (fsuc (fsuc (fsuc fzero))))) , p) = Σ≡Prop (λ z → isSetBool (S.q16-member z) true) refl
q-represents ((fzero , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , p) = Σ≡Prop (λ z → isSetBool (S.q16-member z) true) refl
q-represents ((fzero , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , p) = Σ≡Prop (λ z → isSetBool (S.q16-member z) true) refl
q-represents ((fzero , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , p) = Σ≡Prop (λ z → isSetBool (S.q16-member z) true) refl
q-represents ((fzero , (fsuc fzero) , fzero) , p) = Σ≡Prop (λ z → isSetBool (S.q16-member z) true) refl
q-represents ((fzero , (fsuc fzero) , (fsuc fzero)) , p) = Σ≡Prop (λ z → isSetBool (S.q16-member z) true) refl
q-represents ((fzero , (fsuc fzero) , (fsuc (fsuc fzero))) , p) = Σ≡Prop (λ z → isSetBool (S.q16-member z) true) refl
q-represents ((fzero , (fsuc fzero) , (fsuc (fsuc (fsuc fzero)))) , p) = Σ≡Prop (λ z → isSetBool (S.q16-member z) true) refl
q-represents ((fzero , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc fzero))))) , p) = Σ≡Prop (λ z → isSetBool (S.q16-member z) true) refl
q-represents ((fzero , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , p) = Σ≡Prop (λ z → isSetBool (S.q16-member z) true) refl
q-represents ((fzero , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , p) = Σ≡Prop (λ z → isSetBool (S.q16-member z) true) refl
q-represents ((fzero , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , p) = Σ≡Prop (λ z → isSetBool (S.q16-member z) true) refl
q-represents (((fsuc fzero) , fzero , fzero) , p) = Empty.rec (false≢true p)
q-represents (((fsuc fzero) , fzero , (fsuc fzero)) , p) = Empty.rec (false≢true p)
q-represents (((fsuc fzero) , fzero , (fsuc (fsuc fzero))) , p) = Empty.rec (false≢true p)
q-represents (((fsuc fzero) , fzero , (fsuc (fsuc (fsuc fzero)))) , p) = Empty.rec (false≢true p)
q-represents (((fsuc fzero) , fzero , (fsuc (fsuc (fsuc (fsuc fzero))))) , p) = Empty.rec (false≢true p)
q-represents (((fsuc fzero) , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , p) = Empty.rec (false≢true p)
q-represents (((fsuc fzero) , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , p) = Empty.rec (false≢true p)
q-represents (((fsuc fzero) , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , p) = Empty.rec (false≢true p)
q-represents (((fsuc fzero) , (fsuc fzero) , fzero) , p) = Empty.rec (false≢true p)
q-represents (((fsuc fzero) , (fsuc fzero) , (fsuc fzero)) , p) = Empty.rec (false≢true p)
q-represents (((fsuc fzero) , (fsuc fzero) , (fsuc (fsuc fzero))) , p) = Empty.rec (false≢true p)
q-represents (((fsuc fzero) , (fsuc fzero) , (fsuc (fsuc (fsuc fzero)))) , p) = Empty.rec (false≢true p)
q-represents (((fsuc fzero) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc fzero))))) , p) = Empty.rec (false≢true p)
q-represents (((fsuc fzero) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , p) = Empty.rec (false≢true p)
q-represents (((fsuc fzero) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , p) = Empty.rec (false≢true p)
q-represents (((fsuc fzero) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , p) = Empty.rec (false≢true p)
q-represents (((fsuc (fsuc fzero)) , fzero , fzero) , p) = Empty.rec (false≢true p)
q-represents (((fsuc (fsuc fzero)) , fzero , (fsuc fzero)) , p) = Empty.rec (false≢true p)
q-represents (((fsuc (fsuc fzero)) , fzero , (fsuc (fsuc fzero))) , p) = Empty.rec (false≢true p)
q-represents (((fsuc (fsuc fzero)) , fzero , (fsuc (fsuc (fsuc fzero)))) , p) = Empty.rec (false≢true p)
q-represents (((fsuc (fsuc fzero)) , fzero , (fsuc (fsuc (fsuc (fsuc fzero))))) , p) = Empty.rec (false≢true p)
q-represents (((fsuc (fsuc fzero)) , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , p) = Empty.rec (false≢true p)
q-represents (((fsuc (fsuc fzero)) , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , p) = Empty.rec (false≢true p)
q-represents (((fsuc (fsuc fzero)) , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , p) = Empty.rec (false≢true p)
q-represents (((fsuc (fsuc fzero)) , (fsuc fzero) , fzero) , p) = Empty.rec (false≢true p)
q-represents (((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc fzero)) , p) = Empty.rec (false≢true p)
q-represents (((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc (fsuc fzero))) , p) = Empty.rec (false≢true p)
q-represents (((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc (fsuc (fsuc fzero)))) , p) = Empty.rec (false≢true p)
q-represents (((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc fzero))))) , p) = Empty.rec (false≢true p)
q-represents (((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , p) = Empty.rec (false≢true p)
q-represents (((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , p) = Empty.rec (false≢true p)
q-represents (((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , p) = Empty.rec (false≢true p)
module QuaternionComplete = QuaternionWords.Complete q-spelling q-represents

module Quaternion {ℓ : Level} (G : Group ℓ) (x y : G .fst)
  (half : C.Operations.power G x 4 ≡ GroupStr._·_ (G .snd) y y)
  (reverse : C.Operations.conjugate G y x ≡ GroupStr.inv (G .snd) x) where
  private module K = GroupStr (G .snd)
  open R.Rules G x y 4 7 refl half reverse
  evaluate : S.Q16 .fst → G .fst
  evaluate b = value (q-spelling b)
  append-generator : (b : S.Q16 .fst) (s : Bool) (t : G .fst)
    → run (q-spelling b) (K._·_ (generator s) t)
      ≡ run (q-spelling (GroupStr._·_ (S.Q16 .snd) b (q-generator s))) t
  append-generator ((fzero , fzero , fzero) , p) true t = refl
  append-generator ((fzero , fzero , fzero) , p) false t = refl
  append-generator ((fzero , fzero , (fsuc fzero)) , p) true t = refl
  append-generator ((fzero , fzero , (fsuc fzero)) , p) false t = refl
  append-generator ((fzero , fzero , (fsuc (fsuc fzero))) , p) true t = refl
  append-generator ((fzero , fzero , (fsuc (fsuc fzero))) , p) false t = refl
  append-generator ((fzero , fzero , (fsuc (fsuc (fsuc fzero)))) , p) true t = refl
  append-generator ((fzero , fzero , (fsuc (fsuc (fsuc fzero)))) , p) false t = refl
  append-generator ((fzero , fzero , (fsuc (fsuc (fsuc (fsuc fzero))))) , p) true t = refl
  append-generator ((fzero , fzero , (fsuc (fsuc (fsuc (fsuc fzero))))) , p) false t = refl
  append-generator ((fzero , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , p) true t = refl
  append-generator ((fzero , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , p) false t = refl
  append-generator ((fzero , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , p) true t = refl
  append-generator ((fzero , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , p) false t = refl
  append-generator ((fzero , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , p) true t = (period-rule t)
  append-generator ((fzero , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , p) false t = refl
  append-generator ((fzero , (fsuc fzero) , fzero) , p) true t = (slide-rule t)
  append-generator ((fzero , (fsuc fzero) , fzero) , p) false t = (half-rule t)
  append-generator ((fzero , (fsuc fzero) , (fsuc fzero)) , p) true t = (cong (run (true ∷ [])) (slide-rule t)) ∙ (period-rule (run (false ∷ []) t))
  append-generator ((fzero , (fsuc fzero) , (fsuc fzero)) , p) false t = (cong (run (true ∷ [])) (half-rule t))
  append-generator ((fzero , (fsuc fzero) , (fsuc (fsuc fzero))) , p) true t = (cong (run (true ∷ true ∷ [])) (slide-rule t)) ∙ (period-rule (run (true ∷ false ∷ []) t))
  append-generator ((fzero , (fsuc fzero) , (fsuc (fsuc fzero))) , p) false t = (cong (run (true ∷ true ∷ [])) (half-rule t))
  append-generator ((fzero , (fsuc fzero) , (fsuc (fsuc (fsuc fzero)))) , p) true t = (cong (run (true ∷ true ∷ true ∷ [])) (slide-rule t)) ∙ (period-rule (run (true ∷ true ∷ false ∷ []) t))
  append-generator ((fzero , (fsuc fzero) , (fsuc (fsuc (fsuc fzero)))) , p) false t = (cong (run (true ∷ true ∷ true ∷ [])) (half-rule t))
  append-generator ((fzero , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc fzero))))) , p) true t = (cong (run (true ∷ true ∷ true ∷ true ∷ [])) (slide-rule t)) ∙ (period-rule (run (true ∷ true ∷ true ∷ false ∷ []) t))
  append-generator ((fzero , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc fzero))))) , p) false t = (cong (run (true ∷ true ∷ true ∷ true ∷ [])) (half-rule t)) ∙ (period-rule t)
  append-generator ((fzero , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , p) true t = (cong (run (true ∷ true ∷ true ∷ true ∷ true ∷ [])) (slide-rule t)) ∙ (period-rule (run (true ∷ true ∷ true ∷ true ∷ false ∷ []) t))
  append-generator ((fzero , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , p) false t = (cong (run (true ∷ true ∷ true ∷ true ∷ true ∷ [])) (half-rule t)) ∙ (period-rule (run (true ∷ []) t))
  append-generator ((fzero , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , p) true t = (cong (run (true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ [])) (slide-rule t)) ∙ (period-rule (run (true ∷ true ∷ true ∷ true ∷ true ∷ false ∷ []) t))
  append-generator ((fzero , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , p) false t = (cong (run (true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ [])) (half-rule t)) ∙ (period-rule (run (true ∷ true ∷ []) t))
  append-generator ((fzero , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , p) true t = (cong (run (true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ [])) (slide-rule t)) ∙ (period-rule (run (true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ false ∷ []) t))
  append-generator ((fzero , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , p) false t = (cong (run (true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ [])) (half-rule t)) ∙ (period-rule (run (true ∷ true ∷ true ∷ []) t))
  append-generator (((fsuc fzero) , fzero , fzero) , p) s t = Empty.rec (false≢true p)
  append-generator (((fsuc fzero) , fzero , (fsuc fzero)) , p) s t = Empty.rec (false≢true p)
  append-generator (((fsuc fzero) , fzero , (fsuc (fsuc fzero))) , p) s t = Empty.rec (false≢true p)
  append-generator (((fsuc fzero) , fzero , (fsuc (fsuc (fsuc fzero)))) , p) s t = Empty.rec (false≢true p)
  append-generator (((fsuc fzero) , fzero , (fsuc (fsuc (fsuc (fsuc fzero))))) , p) s t = Empty.rec (false≢true p)
  append-generator (((fsuc fzero) , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , p) s t = Empty.rec (false≢true p)
  append-generator (((fsuc fzero) , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , p) s t = Empty.rec (false≢true p)
  append-generator (((fsuc fzero) , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , p) s t = Empty.rec (false≢true p)
  append-generator (((fsuc fzero) , (fsuc fzero) , fzero) , p) s t = Empty.rec (false≢true p)
  append-generator (((fsuc fzero) , (fsuc fzero) , (fsuc fzero)) , p) s t = Empty.rec (false≢true p)
  append-generator (((fsuc fzero) , (fsuc fzero) , (fsuc (fsuc fzero))) , p) s t = Empty.rec (false≢true p)
  append-generator (((fsuc fzero) , (fsuc fzero) , (fsuc (fsuc (fsuc fzero)))) , p) s t = Empty.rec (false≢true p)
  append-generator (((fsuc fzero) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc fzero))))) , p) s t = Empty.rec (false≢true p)
  append-generator (((fsuc fzero) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , p) s t = Empty.rec (false≢true p)
  append-generator (((fsuc fzero) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , p) s t = Empty.rec (false≢true p)
  append-generator (((fsuc fzero) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , p) s t = Empty.rec (false≢true p)
  append-generator (((fsuc (fsuc fzero)) , fzero , fzero) , p) s t = Empty.rec (false≢true p)
  append-generator (((fsuc (fsuc fzero)) , fzero , (fsuc fzero)) , p) s t = Empty.rec (false≢true p)
  append-generator (((fsuc (fsuc fzero)) , fzero , (fsuc (fsuc fzero))) , p) s t = Empty.rec (false≢true p)
  append-generator (((fsuc (fsuc fzero)) , fzero , (fsuc (fsuc (fsuc fzero)))) , p) s t = Empty.rec (false≢true p)
  append-generator (((fsuc (fsuc fzero)) , fzero , (fsuc (fsuc (fsuc (fsuc fzero))))) , p) s t = Empty.rec (false≢true p)
  append-generator (((fsuc (fsuc fzero)) , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , p) s t = Empty.rec (false≢true p)
  append-generator (((fsuc (fsuc fzero)) , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , p) s t = Empty.rec (false≢true p)
  append-generator (((fsuc (fsuc fzero)) , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , p) s t = Empty.rec (false≢true p)
  append-generator (((fsuc (fsuc fzero)) , (fsuc fzero) , fzero) , p) s t = Empty.rec (false≢true p)
  append-generator (((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc fzero)) , p) s t = Empty.rec (false≢true p)
  append-generator (((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc (fsuc fzero))) , p) s t = Empty.rec (false≢true p)
  append-generator (((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc (fsuc (fsuc fzero)))) , p) s t = Empty.rec (false≢true p)
  append-generator (((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc fzero))))) , p) s t = Empty.rec (false≢true p)
  append-generator (((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , p) s t = Empty.rec (false≢true p)
  append-generator (((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , p) s t = Empty.rec (false≢true p)
  append-generator (((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , p) s t = Empty.rec (false≢true p)
  step : (b : S.Q16 .fst) (s : Bool)
    → evaluate (GroupStr._·_ (S.Q16 .snd) b (q-generator s))
      ≡ K._·_ (evaluate b) (generator s)
  step b s = sym (append-generator b s K.1g)
    ∙ cong (run (q-spelling b)) (K.·IdR (generator s))
    ∙ run-product (q-spelling b) (generator s)
  private module Result = QuaternionComplete.Build G generator evaluate refl step
  abstract
    hom : GroupHom S.Q16 G
    hom = Result.hom
    first-readback : hom .fst axial ≡ x
    first-readback = K.·IdR x
    second-readback : hom .fst edge-q ≡ y
    second-readback = K.·IdR y

d-generator : Bool → S.Dic3 .fst
d-generator true = diagonal
d-generator false = edge-d
d-spelling-raw : B.Form → List Bool
d-spelling-raw (fzero , fzero , fzero) = ([])
d-spelling-raw (fzero , fzero , (fsuc fzero)) = ([])
d-spelling-raw (fzero , fzero , (fsuc (fsuc fzero))) = ([])
d-spelling-raw (fzero , fzero , (fsuc (fsuc (fsuc fzero)))) = ([])
d-spelling-raw (fzero , fzero , (fsuc (fsuc (fsuc (fsuc fzero))))) = (true ∷ true ∷ true ∷ [])
d-spelling-raw (fzero , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = ([])
d-spelling-raw (fzero , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = ([])
d-spelling-raw (fzero , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = ([])
d-spelling-raw (fzero , (fsuc fzero) , fzero) = (false ∷ [])
d-spelling-raw (fzero , (fsuc fzero) , (fsuc fzero)) = ([])
d-spelling-raw (fzero , (fsuc fzero) , (fsuc (fsuc fzero))) = ([])
d-spelling-raw (fzero , (fsuc fzero) , (fsuc (fsuc (fsuc fzero)))) = ([])
d-spelling-raw (fzero , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc fzero))))) = (true ∷ true ∷ true ∷ false ∷ [])
d-spelling-raw (fzero , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = ([])
d-spelling-raw (fzero , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = ([])
d-spelling-raw (fzero , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = ([])
d-spelling-raw ((fsuc fzero) , fzero , fzero) = (true ∷ true ∷ true ∷ true ∷ [])
d-spelling-raw ((fsuc fzero) , fzero , (fsuc fzero)) = ([])
d-spelling-raw ((fsuc fzero) , fzero , (fsuc (fsuc fzero))) = ([])
d-spelling-raw ((fsuc fzero) , fzero , (fsuc (fsuc (fsuc fzero)))) = ([])
d-spelling-raw ((fsuc fzero) , fzero , (fsuc (fsuc (fsuc (fsuc fzero))))) = (true ∷ [])
d-spelling-raw ((fsuc fzero) , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = ([])
d-spelling-raw ((fsuc fzero) , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = ([])
d-spelling-raw ((fsuc fzero) , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = ([])
d-spelling-raw ((fsuc fzero) , (fsuc fzero) , fzero) = (true ∷ true ∷ false ∷ [])
d-spelling-raw ((fsuc fzero) , (fsuc fzero) , (fsuc fzero)) = ([])
d-spelling-raw ((fsuc fzero) , (fsuc fzero) , (fsuc (fsuc fzero))) = ([])
d-spelling-raw ((fsuc fzero) , (fsuc fzero) , (fsuc (fsuc (fsuc fzero)))) = ([])
d-spelling-raw ((fsuc fzero) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc fzero))))) = (true ∷ true ∷ true ∷ true ∷ true ∷ false ∷ [])
d-spelling-raw ((fsuc fzero) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = ([])
d-spelling-raw ((fsuc fzero) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = ([])
d-spelling-raw ((fsuc fzero) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = ([])
d-spelling-raw ((fsuc (fsuc fzero)) , fzero , fzero) = (true ∷ true ∷ [])
d-spelling-raw ((fsuc (fsuc fzero)) , fzero , (fsuc fzero)) = ([])
d-spelling-raw ((fsuc (fsuc fzero)) , fzero , (fsuc (fsuc fzero))) = ([])
d-spelling-raw ((fsuc (fsuc fzero)) , fzero , (fsuc (fsuc (fsuc fzero)))) = ([])
d-spelling-raw ((fsuc (fsuc fzero)) , fzero , (fsuc (fsuc (fsuc (fsuc fzero))))) = (true ∷ true ∷ true ∷ true ∷ true ∷ [])
d-spelling-raw ((fsuc (fsuc fzero)) , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = ([])
d-spelling-raw ((fsuc (fsuc fzero)) , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = ([])
d-spelling-raw ((fsuc (fsuc fzero)) , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = ([])
d-spelling-raw ((fsuc (fsuc fzero)) , (fsuc fzero) , fzero) = (true ∷ true ∷ true ∷ true ∷ false ∷ [])
d-spelling-raw ((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc fzero)) = ([])
d-spelling-raw ((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc (fsuc fzero))) = ([])
d-spelling-raw ((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc (fsuc (fsuc fzero)))) = ([])
d-spelling-raw ((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc fzero))))) = (true ∷ false ∷ [])
d-spelling-raw ((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = ([])
d-spelling-raw ((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = ([])
d-spelling-raw ((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = ([])
d-spelling : S.Dic3 .fst → List Bool
d-spelling b = d-spelling-raw (b .fst)
module DiagonalWords = P.Presentation S.Dic3 d-generator
d-represents : (b : S.Dic3 .fst)
  → DiagonalWords.walk (GroupStr.1g (S.Dic3 .snd)) (d-spelling b) ≡ b
d-represents ((fzero , fzero , fzero) , p) = Σ≡Prop (λ z → isSetBool (S.dic3-member z) true) refl
d-represents ((fzero , fzero , (fsuc fzero)) , p) = Empty.rec (false≢true p)
d-represents ((fzero , fzero , (fsuc (fsuc fzero))) , p) = Empty.rec (false≢true p)
d-represents ((fzero , fzero , (fsuc (fsuc (fsuc fzero)))) , p) = Empty.rec (false≢true p)
d-represents ((fzero , fzero , (fsuc (fsuc (fsuc (fsuc fzero))))) , p) = Σ≡Prop (λ z → isSetBool (S.dic3-member z) true) refl
d-represents ((fzero , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , p) = Empty.rec (false≢true p)
d-represents ((fzero , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , p) = Empty.rec (false≢true p)
d-represents ((fzero , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , p) = Empty.rec (false≢true p)
d-represents ((fzero , (fsuc fzero) , fzero) , p) = Σ≡Prop (λ z → isSetBool (S.dic3-member z) true) refl
d-represents ((fzero , (fsuc fzero) , (fsuc fzero)) , p) = Empty.rec (false≢true p)
d-represents ((fzero , (fsuc fzero) , (fsuc (fsuc fzero))) , p) = Empty.rec (false≢true p)
d-represents ((fzero , (fsuc fzero) , (fsuc (fsuc (fsuc fzero)))) , p) = Empty.rec (false≢true p)
d-represents ((fzero , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc fzero))))) , p) = Σ≡Prop (λ z → isSetBool (S.dic3-member z) true) refl
d-represents ((fzero , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , p) = Empty.rec (false≢true p)
d-represents ((fzero , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , p) = Empty.rec (false≢true p)
d-represents ((fzero , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , p) = Empty.rec (false≢true p)
d-represents (((fsuc fzero) , fzero , fzero) , p) = Σ≡Prop (λ z → isSetBool (S.dic3-member z) true) refl
d-represents (((fsuc fzero) , fzero , (fsuc fzero)) , p) = Empty.rec (false≢true p)
d-represents (((fsuc fzero) , fzero , (fsuc (fsuc fzero))) , p) = Empty.rec (false≢true p)
d-represents (((fsuc fzero) , fzero , (fsuc (fsuc (fsuc fzero)))) , p) = Empty.rec (false≢true p)
d-represents (((fsuc fzero) , fzero , (fsuc (fsuc (fsuc (fsuc fzero))))) , p) = Σ≡Prop (λ z → isSetBool (S.dic3-member z) true) refl
d-represents (((fsuc fzero) , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , p) = Empty.rec (false≢true p)
d-represents (((fsuc fzero) , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , p) = Empty.rec (false≢true p)
d-represents (((fsuc fzero) , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , p) = Empty.rec (false≢true p)
d-represents (((fsuc fzero) , (fsuc fzero) , fzero) , p) = Σ≡Prop (λ z → isSetBool (S.dic3-member z) true) refl
d-represents (((fsuc fzero) , (fsuc fzero) , (fsuc fzero)) , p) = Empty.rec (false≢true p)
d-represents (((fsuc fzero) , (fsuc fzero) , (fsuc (fsuc fzero))) , p) = Empty.rec (false≢true p)
d-represents (((fsuc fzero) , (fsuc fzero) , (fsuc (fsuc (fsuc fzero)))) , p) = Empty.rec (false≢true p)
d-represents (((fsuc fzero) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc fzero))))) , p) = Σ≡Prop (λ z → isSetBool (S.dic3-member z) true) refl
d-represents (((fsuc fzero) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , p) = Empty.rec (false≢true p)
d-represents (((fsuc fzero) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , p) = Empty.rec (false≢true p)
d-represents (((fsuc fzero) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , p) = Empty.rec (false≢true p)
d-represents (((fsuc (fsuc fzero)) , fzero , fzero) , p) = Σ≡Prop (λ z → isSetBool (S.dic3-member z) true) refl
d-represents (((fsuc (fsuc fzero)) , fzero , (fsuc fzero)) , p) = Empty.rec (false≢true p)
d-represents (((fsuc (fsuc fzero)) , fzero , (fsuc (fsuc fzero))) , p) = Empty.rec (false≢true p)
d-represents (((fsuc (fsuc fzero)) , fzero , (fsuc (fsuc (fsuc fzero)))) , p) = Empty.rec (false≢true p)
d-represents (((fsuc (fsuc fzero)) , fzero , (fsuc (fsuc (fsuc (fsuc fzero))))) , p) = Σ≡Prop (λ z → isSetBool (S.dic3-member z) true) refl
d-represents (((fsuc (fsuc fzero)) , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , p) = Empty.rec (false≢true p)
d-represents (((fsuc (fsuc fzero)) , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , p) = Empty.rec (false≢true p)
d-represents (((fsuc (fsuc fzero)) , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , p) = Empty.rec (false≢true p)
d-represents (((fsuc (fsuc fzero)) , (fsuc fzero) , fzero) , p) = Σ≡Prop (λ z → isSetBool (S.dic3-member z) true) refl
d-represents (((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc fzero)) , p) = Empty.rec (false≢true p)
d-represents (((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc (fsuc fzero))) , p) = Empty.rec (false≢true p)
d-represents (((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc (fsuc (fsuc fzero)))) , p) = Empty.rec (false≢true p)
d-represents (((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc fzero))))) , p) = Σ≡Prop (λ z → isSetBool (S.dic3-member z) true) refl
d-represents (((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , p) = Empty.rec (false≢true p)
d-represents (((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , p) = Empty.rec (false≢true p)
d-represents (((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , p) = Empty.rec (false≢true p)
module DiagonalComplete = DiagonalWords.Complete d-spelling d-represents

module Diagonal {ℓ : Level} (G : Group ℓ) (x y : G .fst)
  (half : C.Operations.power G x 3 ≡ GroupStr._·_ (G .snd) y y)
  (reverse : C.Operations.conjugate G y x ≡ GroupStr.inv (G .snd) x) where
  private module K = GroupStr (G .snd)
  open R.Rules G x y 3 5 refl half reverse
  evaluate : S.Dic3 .fst → G .fst
  evaluate b = value (d-spelling b)
  append-generator : (b : S.Dic3 .fst) (s : Bool) (t : G .fst)
    → run (d-spelling b) (K._·_ (generator s) t)
      ≡ run (d-spelling (GroupStr._·_ (S.Dic3 .snd) b (d-generator s))) t
  append-generator ((fzero , fzero , fzero) , p) true t = refl
  append-generator ((fzero , fzero , fzero) , p) false t = refl
  append-generator ((fzero , fzero , (fsuc fzero)) , p) s t = Empty.rec (false≢true p)
  append-generator ((fzero , fzero , (fsuc (fsuc fzero))) , p) s t = Empty.rec (false≢true p)
  append-generator ((fzero , fzero , (fsuc (fsuc (fsuc fzero)))) , p) s t = Empty.rec (false≢true p)
  append-generator ((fzero , fzero , (fsuc (fsuc (fsuc (fsuc fzero))))) , p) true t = refl
  append-generator ((fzero , fzero , (fsuc (fsuc (fsuc (fsuc fzero))))) , p) false t = refl
  append-generator ((fzero , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , p) s t = Empty.rec (false≢true p)
  append-generator ((fzero , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , p) s t = Empty.rec (false≢true p)
  append-generator ((fzero , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , p) s t = Empty.rec (false≢true p)
  append-generator ((fzero , (fsuc fzero) , fzero) , p) true t = (slide-rule t)
  append-generator ((fzero , (fsuc fzero) , fzero) , p) false t = (half-rule t)
  append-generator ((fzero , (fsuc fzero) , (fsuc fzero)) , p) s t = Empty.rec (false≢true p)
  append-generator ((fzero , (fsuc fzero) , (fsuc (fsuc fzero))) , p) s t = Empty.rec (false≢true p)
  append-generator ((fzero , (fsuc fzero) , (fsuc (fsuc (fsuc fzero)))) , p) s t = Empty.rec (false≢true p)
  append-generator ((fzero , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc fzero))))) , p) true t = (cong (run (true ∷ true ∷ true ∷ [])) (slide-rule t)) ∙ (period-rule (run (true ∷ true ∷ false ∷ []) t))
  append-generator ((fzero , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc fzero))))) , p) false t = (cong (run (true ∷ true ∷ true ∷ [])) (half-rule t)) ∙ (period-rule t)
  append-generator ((fzero , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , p) s t = Empty.rec (false≢true p)
  append-generator ((fzero , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , p) s t = Empty.rec (false≢true p)
  append-generator ((fzero , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , p) s t = Empty.rec (false≢true p)
  append-generator (((fsuc fzero) , fzero , fzero) , p) true t = refl
  append-generator (((fsuc fzero) , fzero , fzero) , p) false t = refl
  append-generator (((fsuc fzero) , fzero , (fsuc fzero)) , p) s t = Empty.rec (false≢true p)
  append-generator (((fsuc fzero) , fzero , (fsuc (fsuc fzero))) , p) s t = Empty.rec (false≢true p)
  append-generator (((fsuc fzero) , fzero , (fsuc (fsuc (fsuc fzero)))) , p) s t = Empty.rec (false≢true p)
  append-generator (((fsuc fzero) , fzero , (fsuc (fsuc (fsuc (fsuc fzero))))) , p) true t = refl
  append-generator (((fsuc fzero) , fzero , (fsuc (fsuc (fsuc (fsuc fzero))))) , p) false t = refl
  append-generator (((fsuc fzero) , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , p) s t = Empty.rec (false≢true p)
  append-generator (((fsuc fzero) , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , p) s t = Empty.rec (false≢true p)
  append-generator (((fsuc fzero) , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , p) s t = Empty.rec (false≢true p)
  append-generator (((fsuc fzero) , (fsuc fzero) , fzero) , p) true t = (cong (run (true ∷ true ∷ [])) (slide-rule t)) ∙ (period-rule (run (true ∷ false ∷ []) t))
  append-generator (((fsuc fzero) , (fsuc fzero) , fzero) , p) false t = (cong (run (true ∷ true ∷ [])) (half-rule t))
  append-generator (((fsuc fzero) , (fsuc fzero) , (fsuc fzero)) , p) s t = Empty.rec (false≢true p)
  append-generator (((fsuc fzero) , (fsuc fzero) , (fsuc (fsuc fzero))) , p) s t = Empty.rec (false≢true p)
  append-generator (((fsuc fzero) , (fsuc fzero) , (fsuc (fsuc (fsuc fzero)))) , p) s t = Empty.rec (false≢true p)
  append-generator (((fsuc fzero) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc fzero))))) , p) true t = (cong (run (true ∷ true ∷ true ∷ true ∷ true ∷ [])) (slide-rule t)) ∙ (period-rule (run (true ∷ true ∷ true ∷ true ∷ false ∷ []) t))
  append-generator (((fsuc fzero) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc fzero))))) , p) false t = (cong (run (true ∷ true ∷ true ∷ true ∷ true ∷ [])) (half-rule t)) ∙ (period-rule (run (true ∷ true ∷ []) t))
  append-generator (((fsuc fzero) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , p) s t = Empty.rec (false≢true p)
  append-generator (((fsuc fzero) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , p) s t = Empty.rec (false≢true p)
  append-generator (((fsuc fzero) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , p) s t = Empty.rec (false≢true p)
  append-generator (((fsuc (fsuc fzero)) , fzero , fzero) , p) true t = refl
  append-generator (((fsuc (fsuc fzero)) , fzero , fzero) , p) false t = refl
  append-generator (((fsuc (fsuc fzero)) , fzero , (fsuc fzero)) , p) s t = Empty.rec (false≢true p)
  append-generator (((fsuc (fsuc fzero)) , fzero , (fsuc (fsuc fzero))) , p) s t = Empty.rec (false≢true p)
  append-generator (((fsuc (fsuc fzero)) , fzero , (fsuc (fsuc (fsuc fzero)))) , p) s t = Empty.rec (false≢true p)
  append-generator (((fsuc (fsuc fzero)) , fzero , (fsuc (fsuc (fsuc (fsuc fzero))))) , p) true t = (period-rule t)
  append-generator (((fsuc (fsuc fzero)) , fzero , (fsuc (fsuc (fsuc (fsuc fzero))))) , p) false t = refl
  append-generator (((fsuc (fsuc fzero)) , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , p) s t = Empty.rec (false≢true p)
  append-generator (((fsuc (fsuc fzero)) , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , p) s t = Empty.rec (false≢true p)
  append-generator (((fsuc (fsuc fzero)) , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , p) s t = Empty.rec (false≢true p)
  append-generator (((fsuc (fsuc fzero)) , (fsuc fzero) , fzero) , p) true t = (cong (run (true ∷ true ∷ true ∷ true ∷ [])) (slide-rule t)) ∙ (period-rule (run (true ∷ true ∷ true ∷ false ∷ []) t))
  append-generator (((fsuc (fsuc fzero)) , (fsuc fzero) , fzero) , p) false t = (cong (run (true ∷ true ∷ true ∷ true ∷ [])) (half-rule t)) ∙ (period-rule (run (true ∷ []) t))
  append-generator (((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc fzero)) , p) s t = Empty.rec (false≢true p)
  append-generator (((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc (fsuc fzero))) , p) s t = Empty.rec (false≢true p)
  append-generator (((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc (fsuc (fsuc fzero)))) , p) s t = Empty.rec (false≢true p)
  append-generator (((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc fzero))))) , p) true t = (cong (run (true ∷ [])) (slide-rule t)) ∙ (period-rule (run (false ∷ []) t))
  append-generator (((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc fzero))))) , p) false t = (cong (run (true ∷ [])) (half-rule t))
  append-generator (((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , p) s t = Empty.rec (false≢true p)
  append-generator (((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , p) s t = Empty.rec (false≢true p)
  append-generator (((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , p) s t = Empty.rec (false≢true p)
  step : (b : S.Dic3 .fst) (s : Bool)
    → evaluate (GroupStr._·_ (S.Dic3 .snd) b (d-generator s))
      ≡ K._·_ (evaluate b) (generator s)
  step b s = sym (append-generator b s K.1g)
    ∙ cong (run (d-spelling b)) (K.·IdR (generator s))
    ∙ run-product (d-spelling b) (generator s)
  private module Result = DiagonalComplete.Build G generator evaluate refl step
  abstract
    hom : GroupHom S.Dic3 G
    hom = Result.hom
    first-readback : hom .fst diagonal ≡ x
    first-readback = K.·IdR x
    second-readback : hom .fst edge-d ≡ y
    second-readback = K.·IdR y

