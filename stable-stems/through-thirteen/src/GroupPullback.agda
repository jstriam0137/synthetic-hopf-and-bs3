{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module GroupPullback where

-- A square with a surjective left edge is a pullback if the two
-- projections separate points and the map on kernels is onto.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma using (Σ≡Prop; ≡-×; _×_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (Subgroup; Subgroup→Group; isSubgroup)
open IsGroupHom
open isSubgroup

module Over {B C D : Group₀} (f : GroupHom B D) (g : GroupHom C D) where
  private
    module Z = GroupStr (snd D)
    module V = GroupStr (snd B)
    module W = GroupStr (snd C)

    graph : Subgroup (DirProd B C)
    fst graph (b , c) = (fst f b ≡ fst g c) , Z.is-set _ _
    id-closed (snd graph) = pres1 (snd f) ∙ sym (pres1 (snd g))
    op-closed (snd graph) {b , c} {d , e} p q =
      pres· (snd f) b d ∙ cong₂ Z._·_ p q ∙ sym (pres· (snd g) c e)
    inv-closed (snd graph) {b , c} p =
      presinv (snd f) b ∙ cong Z.inv p ∙ sym (presinv (snd g) c)

  product : Group₀
  product = Subgroup→Group (DirProd B C) graph

  module Square {A : Group₀} (s : GroupHom A B) (r : GroupHom A C)
    (commute : (x : fst A) → fst f (fst s x) ≡ fst g (fst r x)) where
    private module U = GroupStr (snd A)

    pair : GroupHom A product
    fst pair x = (fst s x , fst r x) , commute x
    snd pair = makeIsGroupHom λ x y → Σ≡Prop (λ _ → Z.is-set _ _)
      (≡-× (pres· (snd s) x y) (pres· (snd r) x y))

    Covers = (c : fst C) → isInKer g c →
      T.∥ Σ[ x ∈ fst A ] isInKer s x × (fst r x ≡ c) ∥₁

    private
      opaque
        onto : isSurjective s → Covers → isSurjective pair
        onto surject cover ((b , c) , p) = T.rec T.squash₁ step (surject b)
          where
          step : (Σ[ x ∈ fst A ] fst s x ≡ b) → isInIm pair ((b , c) , p)
          step (x , q) = T.map adjust (cover delta trivial)
            where
            delta : fst C
            delta = c W.· W.inv (fst r x)
            trivial : isInKer g delta
            trivial = pres· (snd g) c (W.inv (fst r x))
              ∙ cong₂ Z._·_ (sym p ∙ cong (fst f) (sym q) ∙ commute x)
                (presinv (snd g) (fst r x)) ∙ Z.·InvR _
            adjust : (Σ[ a ∈ fst A ] isInKer s a × (fst r a ≡ delta)) →
              Σ[ y ∈ fst A ] fst pair y ≡ ((b , c) , p)
            adjust (a , t , u) = a U.· x , Σ≡Prop (λ _ → Z.is-set _ _) (≡-×
              (pres· (snd s) a x ∙ cong₂ V._·_ t q ∙ V.·IdL _)
              (pres· (snd r) a x ∙ cong (W._· fst r x) u
                ∙ sym (W.·Assoc c _ _) ∙ cong (c W.·_) (W.·InvL _) ∙ W.·IdR _))

    classify : isSurjective s →
      ((x y : fst A) → fst s x ≡ fst s y → fst r x ≡ fst r y → x ≡ y) →
      Covers → GroupEquiv A product
    classify surject joint cover = BijectionIsoToGroupEquiv (bijIso pair
      (isMono→isInjective pair (λ {x} {y} p → joint x y
        (cong (λ u → fst (fst u)) p) (cong (λ u → snd (fst u)) p))) (onto surject cover))
