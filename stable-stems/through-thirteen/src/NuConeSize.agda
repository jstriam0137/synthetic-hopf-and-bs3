{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NuConeSize where

-- A second point of one fibre would produce two disjoint copies of
-- the eight-element quotient. The finite-family formulation works
-- without decidable equality on the two-cell group.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEquiv; invEq; retEq; secEq)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Fin.Base using (Fin; injectSuc; toℕ-injective)
open import Cubical.Data.Fin.Properties using (Fin+≅Fin⊎Fin; pigeonhole-special)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (isSurjective; IsGroupHom; GroupHom; isInKer; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono; isPropIsInjective)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import StemThree.FiniteFamilyBound using (Bound; Labels; isPropBound)
open import StemThree.BoundTransfers using (finite-cover-bound)
open import NuConeExact using (Nine; Cone; top)
open import ThirteenImage using (ν-action)
import ThirteenCollapse
open import NuConeChoice using (include; retract)
import NineSplitting
import NinthStem
open IsGroupHom

module TwoCopies {G V : Group₀} (p : GroupHom G V) (s : GroupHom V G)
  (r : (x : fst V) → fst p (fst s x) ≡ x) (e : Fin 8 ≃ fst V) where
  private
    module A = GroupStr (snd G)
    module B = GroupStr (snd V)
    a : Fin 8 → fst G
    a i = fst s (fst e i)

    module Fibre (x : fst G) (z : isInKer p x) where
      F = Fin 8 ⊎ Fin 8
      family : F → fst G
      family (inl i) = a i
      family (inr i) = a i A.· x

      private
        read : fst G → Fin 8
        read t = invEq e (fst p t)

        first : (i : Fin 8) → read (a i) ≡ i
        first i = cong (invEq e) (r (fst e i)) ∙ retEq e i

        last : (i : Fin 8) → read (a i A.· x) ≡ i
        last i = cong (invEq e) (pres· (snd p) (a i) x ∙ cong (fst p (a i) B.·_) z
          ∙ B.·IdR _) ∙ first i

        across : (i j : Fin 8) → a i ≡ a j A.· x → x ≡ A.1g
        across i j q = GroupTheory.·CancelL G (a j) (sym q
          ∙ cong a (sym (first i) ∙ cong read q ∙ last j) ∙ sym (A.·IdR _))

        collide : (i j : F) → (i ≡ j → Empty.⊥) → family i ≡ family j → x ≡ A.1g
        collide (inl i) (inl j) d q = Empty.rec (d (cong inl (sym (first i) ∙ cong read q ∙ first j)))
        collide (inr i) (inr j) d q = Empty.rec (d (cong inr (sym (last i) ∙ cong read q ∙ last j)))
        collide (inl i) (inr j) d q = across i j q
        collide (inr i) (inl j) d q = across j i (sym q)

      encode = Fin+≅Fin⊎Fin 8 8
      test : Fin 16 → fst G
      test i = family (Iso.fun encode i)

      abstract
        collapse : Labels 15 test → x ≡ A.1g
        collapse (label , force) =
          let w = pigeonhole-special label
              i = fst w
              j = fst (snd w) in
          collide (Iso.fun encode i) (Iso.fun encode j)
          (λ q → fst (snd (snd w)) (sym (Iso.ret encode i) ∙ cong (Iso.inv encode) q ∙ Iso.ret encode j))
          (force i j (snd (snd (snd w))))

  abstract
    upper : Bound 15 (fst G) → isInjective p
    upper b x z = T.rec (A.is-set _ _) (Fibre.collapse x z) (b 16 (Fibre.test x z))

    sharp : isInjective p → Bound 8 (fst G)
    sharp mono = finite-cover-bound a λ x → T.∣ invEq e (fst p x) ,
      isInjective→isMono p mono {x = a (invEq e (fst p x))} {y = x}
        (r (fst e (invEq e (fst p x))) ∙ secEq e (fst p x)) ∣₁

private
  module A = GroupStr (snd Cone)
  module Size = TwoCopies top include retract

count : T.∥ Fin 8 ≃ fst Nine ∥₁
count = T.map (λ e → compEquiv e (compEquiv (invEquiv (fst NineSplitting.four))
    (fst (NineSplitting.ninth-stem 8)))) NinthStem.thirteen-four

abstract
  upper : Bound 15 (fst Cone) → isInjective top
  upper b x q = T.rec (A.is-set _ _) (λ e → Size.upper e b x q) count

  sharp : isInjective top → Bound 8 (fst Cone)
  sharp m = T.rec (isPropBound 8 (fst Cone)) (λ e → Size.sharp e m) count

private
  promote : Fin 8 → Fin 15
  promote i = injectSuc (injectSuc (injectSuc (injectSuc (injectSuc (injectSuc (injectSuc i))))))

weaken : {X : Type₀} → Bound 8 X → Bound 15 X
weaken b n f = T.map (λ { (label , force) →
    (λ i → promote (label i)) , λ i j p → force i j (toℕ-injective {k = 8} (cong fst p)) }) (b n f)

abstract
  criterion : isSurjective ν-action ≡ Bound 15 (fst Cone)
  criterion = ThirteenCollapse.criterion ∙ hPropExt (isPropIsInjective top) (isPropBound 15 _)
    (λ m → weaken (sharp m)) upper

  threshold : Bound 15 (fst Cone) ≡ Bound 8 (fst Cone)
  threshold = hPropExt (isPropBound 15 _) (isPropBound 8 _) (λ b → sharp (upper b)) weaken
