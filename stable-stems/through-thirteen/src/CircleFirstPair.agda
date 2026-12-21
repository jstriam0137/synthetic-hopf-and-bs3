{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CircleFirstPair where

-- The first pair contributes nothing to the stable image.
-- Lift μη through the degree-two Moore space and compose with η.
-- Its projection is μη², so this one composite exhausts the
-- nonzero part of π₂₈ of the pair. Every map to S¹⁵ kills it
-- because the intermediate group π₂₇(S¹⁵) vanishes.
open import Cubical.Foundations.Prelude
import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Data.Nat.Base using (suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (Fin; fzero; fone; flast)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; GroupHom; isSurjective)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemSeven.JamesDescent using (module Tiny)
open import StemThree.FiniteFamilyBound using (Bound; Labels)
open import CellObstruction using (Degree; module Arithmetic)
open import StemSeven.NineRunExcision using (up)
open import EnhancedDegrees using (suspend-degree)
open import LowProducts using (η)
open import CirclePairBounds using (Incidence; module Two)
import MooreIncidence as M
import CircleEtaTop as Test
import MuProduct as Mu
import TwelfthStable
import Toda
open IsGroupHom
open ST using (∣_∣₂)

private
  abstract
    covers : {G H : Group₀} (f : GroupHom G H) → Bound 2 (fst H) →
      (x : fst G) → ¬ isInKer f x → isSurjective f
    covers {G} {H} f small x nz y = T.rec T.squash₁ decide (small 3 family)
      where
      module Y = GroupStr (snd H)
      family : Fin 3 → fst H
      family (0 , _) = Y.1g
      family (1 , _) = fst f x
      family (2 , _) = y
      family (suc (suc (suc _)) , p) = Empty.rec p

      decide : Labels 2 family → isInIm f y
      decide (l , e) with Tiny.repeated (l fzero) (l fone) (l flast)
      ... | inl p = Empty.rec (nz (sym (e fzero fone p)))
      ... | inr (inl p) = T.∣ x , e fone flast p ∣₁
      ... | inr (inr p) = T.∣ GroupStr.1g (snd G) , pres1 (snd f) ∙ e fzero flast p ∣₁

    natural : {X Y : Pointed₀} (f : X →∙ Y) (x : π' 27 X) →
      fst (π'∘∙Hom 27 f) (fst (Mu.Right.by-η X 24) x) ≡
      fst (Mu.Right.by-η Y 24) (fst (π'∘∙Hom 26 f) x)
    natural f = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
      cong ∣_∣₂ (sym (∘∙-assoc f g (η 24)))

module On (u : S₊ 3 → S₊ 3) (inc : Incidence 2 u 2) where
  X = P.cofib∙ (up 13 u)
  g : S₊∙ 16 →∙ S₊∙ 16
  g = up 13 u , refl
  right = Mu.Right.by-η X 24
  module Q = Toda.Triple {m = 25} (idfun∙ (S₊∙ 16)) g

  private
    abstract
      dies : isInKer (π'∘∙Hom 25 g) Test.a
      dies = T.rec (ST.squash₂ _ _) (λ { (p , q) →
        let D = suspend-degree 13 2 2 (u , p) q in
        M.Action.scale 14 24 (4 , refl) g D Test.a
        ∙ Arithmetic.signed (π'Gr 25 (S₊∙ 16)) Test.a (fst D)
          (cong (λ n → pos n ℤ[ π'Gr 25 (S₊∙ 16) ]· Test.a) (fst (snd D)) ∙ Test.two) }) inc

      hits : (x : π' 26 (S₊∙ 16)) → isInKer (π'∘∙Hom 25 g) x →
        ¬ (fst Test.right (fst Test.E x) ≡ 1π' 28) → isSurjective right
      hits = ST.elim (λ _ → isProp→isSet (Cubical.Foundations.HLevels.isPropΠ2 λ _ _ →
        Cubical.Foundations.HLevels.isPropΠ λ _ → T.squash₁)) λ h z live y →
        T.rec T.squash₁ (λ p → covers right (Two.bound u inc) ∣ Q.coextension h p ∣₂
          (λ k → live (cong (fst Test.right) (cong ∣_∣₂ (sym (Q.lift h p)))
            ∙ sym (natural (Q.projection h) ∣ Q.coextension h p ∣₂)
            ∙ cong (fst (π'∘∙Hom 27 (Q.projection h))) k
            ∙ pres1 (snd (π'∘∙Hom 27 (Q.projection h))))) y) (Iso.fun ST.PathIdTrunc₀Iso z)

  abstract
    onto : isSurjective right
    onto = hits Test.a dies Test.live

    zero : (f : X →∙ S₊∙ 15) (x : π' 28 X) → isInKer (π'∘∙Hom 27 f) x
    zero f x = T.rec (ST.squash₂ _ _) (λ { (v , t) →
      cong (fst (π'∘∙Hom 27 f)) (sym t) ∙ natural f v
      ∙ cong (fst (Mu.Right.by-η (S₊∙ 15) 24))
        (isContr→isProp (TwelfthStable.stable 1) _ (1π' 27))
      ∙ pres1 (snd (Mu.Right.by-η (S₊∙ 15) 24)) }) (onto x)
