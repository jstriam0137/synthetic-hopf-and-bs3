{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TripleConeFactor where

-- Read a loop of pointed maps as an actual factorization through
-- the middle cofiber. Keeping track of both point paths makes the
-- collapse the positive suspension, with no change of sign.
open import Cubical.Foundations.Prelude hiding (J)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit; cong-∙)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Susp using (Susp; Susp∙; suspFun∙; north; south; merid)
import HigherStems.TodaCofiber as Cone
import HigherStems.TodaNullVariation as Variation

module For {X Y B D : Pointed₀} (u : B →∙ D) (J : Y →∙ B) (k : X →∙ Y)
    (s : u ∘∙ J ≡ const∙ Y D) (t : J ∘∙ k ≡ const∙ X B) where
  module L = Variation.Adjunct X D
  private module C = Cone.For u J k
  open C.Middle public using (Cofiber; quotient)
  open C public using (collapse)

  U : Cofiber →∙ D
  U = C.extension s

  a : Susp∙ (typ X) →∙ Cofiber
  a = C.coextension t

  private
    pre : const∙ Y D ∘∙ k ≡ const∙ X D
    pre = ΣPathP (refl , sym (rUnit refl))

    post : u ∘∙ const∙ X B ≡ const∙ X D
    post = snd (post∘∙ X u)

  left right : (u ∘∙ J) ∘∙ k ≡ const∙ X D
  left = cong (_∘∙ k) s ∙ pre
  right = ∘∙-assoc u J k ∙ cong (u ∘∙_) t ∙ post

  abstract
    read : L.map (sym left ∙ right) ≡ C.Bracket.representative s t
    read = ΣPathP (funExt eq , refl)
      where
      law : (x : typ X) → (λ i → fst ((sym left ∙ right) i) x) ≡ C.Bracket.loop s t x
      law x = cong-∙ ev (sym left) right
        ∙ cong₂ _∙_ (cong sym (cong-∙ ev (cong (_∘∙ k) s) pre ∙ sym (rUnit _)))
          (cong-∙ ev (∘∙-assoc u J k) (cong (u ∘∙_) t ∙ post) ∙ sym (lUnit _)
           ∙ cong-∙ ev (cong (u ∘∙_) t) post)
        where
        ev : (X →∙ D) → typ D
        ev z = fst z x
      eq : (v : Susp (typ X)) → fst (L.map (sym left ∙ right)) v ≡
        fst (C.Bracket.representative s t) v
      eq north = refl
      eq south = refl
      eq (merid x i) j = law x j i

    factor : L.map (sym left ∙ right) ≡ U ∘∙ a
    factor = read ∙ sym (C.factorization s t)

    projects : collapse ∘∙ a ≡ suspFun∙ (fst k)
    projects = C.coextension-collapse t

    restrict : U ∘∙ quotient ≡ u
    restrict = C.extension-restrict s
