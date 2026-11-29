{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.TranslatedHopf where

-- The original translated Hopf construction for distinct acting and
-- fiber types.  Both translations supply its single flattening, and the
-- complete projection picture is natural under fiber relabeling.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Univalence
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit; tt)
import Cubical.HITs.Susp as S
import Cubical.HITs.Join as J
import Cubical.HITs.Pushout as P
import Cubical.HITs.Pushout.Flattening as Flat
import SyntheticGeometry.BS3.Selected.ProjectedDiamond as Picture

module Bundle {ℓC ℓU : Level} (C : Type ℓC) (U : Type ℓU) (multiply : C → U → U)
  (left : (c : C) → isEquiv (multiply c))
  (right : (u : U) → isEquiv (λ c → multiply c u)) where
  left-equiv : C → U ≃ U
  left-equiv c = multiply c , left c
  right-equiv : U → C ≃ U
  right-equiv u = (λ c → multiply c u) , right u
  Family : S.Susp C → Type ℓU
  Family S.north = U
  Family S.south = U
  Family (S.merid c i) = ua (left-equiv c) i
  private
    module F = Flat.FlatteningLemma {A = C} (λ _ → tt) (λ _ → tt)
      (λ (_ : Unit) → U) (λ (_ : Unit) → U) left-equiv
      using (E; Σf; Σg; module FlattenIso)
    aligned : Iso (Σ (S.Susp C) Family)
      (Σ (P.Pushout (λ (_ : C) → tt) (λ _ → tt)) F.E)
    aligned .Iso.fun (S.north , x) = P.inl tt , x
    aligned .Iso.fun (S.south , x) = P.inr tt , x
    aligned .Iso.fun (S.merid c i , x) = P.push c i , x
    aligned .Iso.inv (P.inl tt , x) = S.north , x
    aligned .Iso.inv (P.inr tt , x) = S.south , x
    aligned .Iso.inv (P.push c i , x) = S.merid c i , x
    aligned .Iso.sec (P.inl tt , x) = refl
    aligned .Iso.sec (P.inr tt , x) = refl
    aligned .Iso.sec (P.push c i , x) = refl
    aligned .Iso.ret (S.north , x) = refl
    aligned .Iso.ret (S.south , x) = refl
    aligned .Iso.ret (S.merid c i , x) = refl
    flat = isoToEquiv (compIso aligned F.FlattenIso.isom)
    vertex : (Unit × U) ≃ U
    vertex = isoToEquiv (iso snd (λ x → tt , x) (λ _ → refl) (λ { (tt , x) → refl }))
    middle : (C × U) ≃ (U × U)
    middle = isoToEquiv (iso (λ { (c , u) → u , multiply c u })
      (λ { (u , v) → invEq (right-equiv u) v , u })
      (λ { (u , v) i → u , secEq (right-equiv u) v i })
      (λ { (c , u) i → retEq (right-equiv u) c i , u }))
    outer : P.Pushout F.Σf F.Σg ≃ J.join U U
    outer = compEquiv
      (P.pushoutEquiv F.Σf F.Σg fst snd middle vertex vertex refl refl)
      (J.joinPushout≃join U U)
  total : Σ (S.Susp C) Family ≃ J.join U U
  total = compEquiv flat outer
  projection : J.join U U → S.Susp C
  projection z = fst (invEq total z)
  longitude : U → U → C
  longitude u v = invEq (right-equiv u) v
  picture : J.join U U → S.Susp C
  picture = Picture.draw longitude
  private
    flat-base : P.Pushout F.Σf F.Σg → S.Susp C
    flat-base (P.inl (tt , u)) = S.north
    flat-base (P.inr (tt , v)) = S.south
    flat-base (P.push (c , u) i) = S.merid c i
    flat-projection : (z : P.Pushout F.Σf F.Σg) → fst (invEq flat z) ≡ flat-base z
    flat-projection (P.inl (tt , u)) = refl
    flat-projection (P.inr (tt , v)) = refl
    flat-projection (P.push (c , u) i) = refl
    outer-edge : (c : C) (u : U) → cong (outer .fst) (P.push (c , u)) ≡ J.push u (multiply c u)
    outer-edge c u = cong-∙∙ (J.joinPushout≃join U U .fst)
      refl (P.push (u , multiply c u)) refl
      ∙ doubleCompPath-elim refl (J.push u (multiply c u)) refl
      ∙ cong (_∙ refl) (sym (lUnit (J.push u (multiply c u))))
      ∙ sym (rUnit (J.push u (multiply c u)))
    read-flat : (z : P.Pushout F.Σf F.Σg) → flat-base z ≡ picture (outer .fst z)
    read-flat (P.inl (tt , u)) = refl
    read-flat (P.inr (tt , v)) = refl
    read-flat (P.push (c , u) i) j =
      (cong S.merid (sym (retEq (right-equiv u) c))
        ∙ sym (cong (cong picture) (outer-edge c u))) j i
  projection-picture : (z : J.join U U) → projection z ≡ picture z
  projection-picture z = flat-projection (invEq outer z)
    ∙ read-flat (invEq outer z) ∙ cong picture (secEq outer z)

module Relabel {ℓC ℓU ℓV : Level}
  (C : Type ℓC) (U : Type ℓU) (m : C → U → U)
  (lm : (c : C) → isEquiv (m c)) (rm : (u : U) → isEquiv (λ c → m c u))
  (V : Type ℓV) (e : U ≃ V) (n : C → V → V)
  (ln : (c : C) → isEquiv (n c)) (rn : (v : V) → isEquiv (λ c → n c v))
  (h : (c : C) (u : U) → e .fst (m c u) ≡ n c (e .fst u)) where
  module Source = Bundle C U m lm rm using (right-equiv; longitude; picture; projection; projection-picture)
  module Target = Bundle C V n ln rn using (right-equiv; longitude; picture; projection; projection-picture)
  ratio : (u v : U) → Target.longitude (e .fst u) (e .fst v) ≡ Source.longitude u v
  ratio u v = isoFunInjective (equivToIso (Target.right-equiv (e .fst u))) _ _
    (secEq (Target.right-equiv (e .fst u)) (e .fst v)
      ∙ sym (sym (h (Source.longitude u v) u)
        ∙ cong (e .fst) (secEq (Source.right-equiv u) v)))
  draw : (z : J.join U U)
    → Target.picture (J.join→ (e .fst) (e .fst) z) ≡ Source.picture z
  draw (J.inl u) = refl
  draw (J.inr v) = refl
  draw (J.push u v i) j = S.merid (ratio u v j) i
  projection : (z : J.join U U)
    → Target.projection (J.join→ (e .fst) (e .fst) z) ≡ Source.projection z
  projection z = Target.projection-picture (J.join→ (e .fst) (e .fst) z)
    ∙ draw z ∙ sym (Source.projection-picture z)
