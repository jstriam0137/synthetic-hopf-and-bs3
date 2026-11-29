{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.HopfProjection where

-- The longitude picture is proved for the actual inverse of the
-- retained flattened Hopf total-space equivalence.  Its ratio is the
-- inverse of that multiplication's own right translation.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Univalence
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Homotopy.Connected
import Cubical.HITs.Susp as S
import Cubical.HITs.Join as J
import Cubical.HITs.Pushout as P
import Cubical.HITs.Pushout.Flattening as Flat
import SyntheticGeometry.BS3.HopfJoin as Hopf
import SyntheticGeometry.BS3.Selected.ProjectedDiamond as Picture
import SyntheticGeometry.BS3.Selected.HopfStage as Original

module Construction {ℓ : Level} (X : Pointed ℓ)
  (multiply : typ X → typ X → typ X)
  (left-unit : (x : typ X) → multiply (pt X) x ≡ x)
  (right-unit : (x : typ X) → multiply x (pt X) ≡ x)
  (connected : isConnected 2 (typ X)) where
  module H = Hopf.Construction X multiply left-unit right-unit connected
    using (Family; left; right; total-join; pointed-total)
  private
    module F = Flat.FlatteningLemma {A = typ X} (λ _ → tt) (λ _ → tt)
      (λ (_ : Unit) → typ X) (λ (_ : Unit) → typ X) H.left
      using (E; Σf; Σg; flatten; module FlattenIso)
    aligned : Iso (Σ (S.Susp (typ X)) H.Family)
      (Σ (P.Pushout (λ (_ : typ X) → tt) (λ _ → tt)) F.E)
    aligned .Iso.fun (S.north , x) = P.inl tt , x
    aligned .Iso.fun (S.south , x) = P.inr tt , x
    aligned .Iso.fun (S.merid a i , x) = P.push a i , x
    aligned .Iso.inv (P.inl tt , x) = S.north , x
    aligned .Iso.inv (P.inr tt , x) = S.south , x
    aligned .Iso.inv (P.push a i , x) = S.merid a i , x
    aligned .Iso.sec (P.inl tt , x) = refl
    aligned .Iso.sec (P.inr tt , x) = refl
    aligned .Iso.sec (P.push a i , x) = refl
    aligned .Iso.ret (S.north , x) = refl
    aligned .Iso.ret (S.south , x) = refl
    aligned .Iso.ret (S.merid a i , x) = refl
    flat : Σ (S.Susp (typ X)) H.Family ≃ P.Pushout F.Σf F.Σg
    flat = isoToEquiv (compIso aligned F.FlattenIso.isom)
    vertex : (Unit × typ X) ≃ typ X
    vertex = isoToEquiv (iso snd (λ x → tt , x) (λ _ → refl) (λ { (tt , x) → refl }))
    middle : (typ X × typ X) ≃ (typ X × typ X)
    middle = isoToEquiv (iso (λ { (a , x) → x , multiply a x })
      (λ { (x , y) → invEq (H.right x) y , x })
      (λ { (x , y) i → x , secEq (H.right x) y i })
      (λ { (a , x) i → retEq (H.right x) a i , x }))
    outer : P.Pushout F.Σf F.Σg ≃ J.join (typ X) (typ X)
    outer = compEquiv
      (P.pushoutEquiv F.Σf F.Σg fst snd middle vertex vertex refl refl)
      (J.joinPushout≃join (typ X) (typ X))
    stages : H.total-join ≡ compEquiv flat outer
    stages = equivEq (funExt same)
      where
      same : (z : Σ (S.Susp (typ X)) H.Family)
        → H.total-join .fst z ≡ outer .fst (flat .fst z)
      same (S.north , x) = refl
      same (S.south , x) = refl
      same (S.merid a i , x) = refl

  longitude : typ X → typ X → typ X
  longitude u v = invEq (H.right u) v
  picture : J.join (typ X) (typ X) → S.Susp (typ X)
  picture = Picture.draw longitude
  projection : J.join (typ X) (typ X) → S.Susp (typ X)
  projection z = fst (invEq H.total-join z)

  private
    flat-base : P.Pushout F.Σf F.Σg → S.Susp (typ X)
    flat-base (P.inl (tt , u)) = S.north
    flat-base (P.inr (tt , v)) = S.south
    flat-base (P.push (a , u) i) = S.merid a i
    flat-projection : (z : P.Pushout F.Σf F.Σg) → fst (invEq flat z) ≡ flat-base z
    flat-projection (P.inl (tt , u)) = refl
    flat-projection (P.inr (tt , v)) = refl
    flat-projection (P.push (a , u) i) = refl
    outer-edge : (a u : typ X)
      → cong (outer .fst) (P.push (a , u)) ≡ J.push u (multiply a u)
    outer-edge a u = cong-∙∙ (J.joinPushout≃join (typ X) (typ X) .fst)
      refl (P.push (u , multiply a u)) refl
      ∙ doubleCompPath-elim refl (J.push u (multiply a u)) refl
      ∙ cong (_∙ refl) (sym (lUnit (J.push u (multiply a u))))
      ∙ sym (rUnit (J.push u (multiply a u)))
    read-flat : (z : P.Pushout F.Σf F.Σg) → flat-base z ≡ picture (outer .fst z)
    read-flat (P.inl (tt , u)) = refl
    read-flat (P.inr (tt , v)) = refl
    read-flat (P.push (a , u) i) j =
      (cong S.merid (sym (retEq (H.right u) a))
        ∙ sym (cong (cong picture) (outer-edge a u))) j i

  projection-picture : (z : J.join (typ X) (typ X)) → projection z ≡ picture z
  projection-picture z = cong (λ e → fst (invEq e z)) stages
    ∙ flat-projection (invEq outer z) ∙ read-flat (invEq outer z)
    ∙ cong picture (secEq outer z)

  north : (u : typ X) → projection (J.inl u) ≡ S.north
  north u = projection-picture (J.inl u)
  south : (u : typ X) → projection (J.inr u) ≡ S.south
  south u = projection-picture (J.inr u)

module Complex = Construction (Original.C , Original.C-point) Original.multiply
  Original.unit-left Original.unit-right Original.C-connected
  using (longitude; picture; projection; projection-picture; north; south; module H)
