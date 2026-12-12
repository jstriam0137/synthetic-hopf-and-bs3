{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module JoinDegree where

-- Unpointed and independent of all sphere charts. The two factors
-- may be presented by different spaces and equivalences.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-comm; +-suc)
open import Cubical.Data.Int using (ℤ; _·_)
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.Sn.Degree public using (degree; degreeComp; degreeComp'; degreeSusp; degreeIdfun)
open import Cubical.HITs.Susp using (Susp; suspFun; merid; north; south; congSuspEquiv)
import Cubical.HITs.Join as J
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ≅ℤ; πₙ'Sⁿ≅ℤ-idfun∙; πₙ'Sⁿ-gen-by-idfun; πₙSⁿ≅HⁿSⁿ)
open import Cubical.ZCohomology.Groups.Sn using (Hⁿ-Sⁿ≅ℤ)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom; GroupIso→GroupHom)
open import Cubical.Algebra.Group.ZAction using (homPresℤ·; _ℤ[_]·_)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
import StemSeven.JamesJoin as JJ
import SyntheticGeometry.BS3.Polar.JoinMaps as JM

via : {n : ℕ} {X : Type₀} → X ≃ S₊ n → (X → X) → ℤ
via {n} a f = degree n (fst a ∘ f ∘ invEq a)

abstract
  pointed : (n : ℕ) (f : S₊∙ (suc n) →∙ S₊∙ (suc n)) →
    degree (suc n) (fst f) ≡ Iso.fun (fst (πₙ'Sⁿ≅ℤ n)) ST.∣ f ∣₂
  pointed n f = let
    h = compGroupHom (GroupEquiv→GroupHom (πₙSⁿ≅HⁿSⁿ n)) (GroupIso→GroupHom (Hⁿ-Sⁿ≅ℤ n))
    k = GroupIso→GroupHom (πₙ'Sⁿ≅ℤ n)
    u = ST.∣ idfun∙ (S₊∙ (suc n)) ∣₂
    m , p = πₙ'Sⁿ-gen-by-idfun n ST.∣ f ∣₂
    in cong (fst h) p ∙ homPresℤ· h u m
      ∙ cong (m ℤ[ ℤGroup ]·_)
        (degreeIdfun (suc n) ∙ sym (πₙ'Sⁿ≅ℤ-idfun∙ n))
      ∙ sym (cong (fst k) p ∙ homPresℤ· k u m)

  charts : (n : ℕ) {X : Type₀} (a b : X ≃ S₊ n) (f : X → X) →
    via a f ≡ via b f
  charts n a b f = let
    u = fst a ∘ f ∘ invEq b
    v = fst b ∘ invEq a
    in cong (degree n) (funExt λ x → cong (fst a ∘ f) (sym (retEq b (invEq a x))))
      ∙ degreeComp n u v ∙ sym (degreeComp' n v u)
      ∙ cong (degree n) (funExt λ x → cong (fst b) (retEq a (f (invEq b x))))

  change : (n : ℕ) {X Y : Type₀} (a : X ≃ S₊ n) (b : Y ≃ S₊ n)
    (e : X ≃ Y) (f : X → X) (g : Y → Y) →
    ((x : X) → fst e (f x) ≡ g (fst e x)) → via a f ≡ via b g
  change n a b e f g h = charts n a (compEquiv e b) f
    ∙ cong (degree n) (funExt λ x → cong (fst b)
      (h (invEq e (invEq b x)) ∙ cong g (secEq e (invEq b x))))

  compose : (n : ℕ) {X : Type₀} (a : X ≃ S₊ n) (f g : X → X) →
    via a (f ∘ g) ≡ via a f · via a g
  compose n a f g = cong (degree n) (funExt λ x → cong (fst a ∘ f) (sym (retEq a (g (invEq a x)))))
    ∙ degreeComp n (fst a ∘ f ∘ invEq a) (fst a ∘ g ∘ invEq a)

  suspension : (n : ℕ) {X : Type₀} (a : X ≃ S₊ (suc n)) (e : Susp X ≃ S₊ (suc (suc n)))
    (f : X → X) → via e (suspFun f) ≡ via a f
  suspension n a e f = charts (suc (suc n)) e (congSuspEquiv a) (suspFun f)
    ∙ cong (degree (suc (suc n))) (funExt natural)
    ∙ sym (degreeSusp (suc n) (fst a ∘ f ∘ invEq a))
    where
    natural : (x : S₊ (suc (suc n))) →
      fst (congSuspEquiv a) (suspFun f (invEq (congSuspEquiv a) x)) ≡
      suspFun (fst a ∘ f ∘ invEq a) x
    natural north = refl
    natural south = refl
    natural (merid x i) = refl

private
  module Raise {X : Type₀} (m : ℕ) (a : X ≃ S₊ (suc m)) where
    sphere : (n : ℕ) → JJ.Suspⁿ n X ≃ S₊ (suc (n + m))
    sphere zero = a
    sphere (suc n) = congSuspEquiv (sphere n)

    abstract
      preserves : (n : ℕ) (f : X → X) → via (sphere n) (JJ.up n f) ≡ via a f
      preserves zero f = refl
      preserves (suc n) f = suspension (n + m) (sphere n) (sphere (suc n)) (JJ.up n f)
        ∙ preserves n f

abstract
  left : (m n : ℕ) {X Y : Type₀} (a : X ≃ S₊ (suc m)) (b : Y ≃ S₊ n)
    (e : J.join X Y ≃ S₊ (suc (suc n + m))) (f : X → X) →
    via e (J.join→ f (idfun _)) ≡ via a f
  left m n {X} a b e f = let c = JM.map-equiv (idEquiv X) b in
    change _ e (Raise.sphere m a (suc n)) (compEquiv c (JJ.chart n X))
      (J.join→ f (idfun _)) (JJ.up (suc n) f)
      (λ x → cong (fst (JJ.chart n X)) (JM.map-compose f (idfun _) (idfun _) (fst b) x
        ∙ sym (JM.map-compose (idfun _) (fst b) f (idfun _) x))
        ∙ JJ.natural n f (fst c x))
      ∙ Raise.preserves m a (suc n) f

  right : (m n : ℕ) {X Y : Type₀} (a : X ≃ S₊ m) (b : Y ≃ S₊ (suc n))
    (e : J.join X Y ≃ S₊ (suc (suc m + n))) (g : Y → Y) →
    via e (J.join→ (idfun _) g) ≡ via b g
  right m n {Y = Y} a b e g = let c = JM.map-equiv a (idEquiv Y) in
    change _ e (Raise.sphere n b (suc m)) (compEquiv c (JJ.left m Y))
      (J.join→ (idfun _) g) (JJ.up (suc m) g)
      (λ x → cong (fst (JJ.left m Y)) (JM.map-compose (idfun _) g (fst a) (idfun _) x
        ∙ sym (JM.map-compose (fst a) (idfun _) (idfun _) g x))
        ∙ JJ.natural-left m g (fst c x))
      ∙ Raise.preserves n b (suc m) g

  product : (m n : ℕ) {X Y : Type₀} (a : X ≃ S₊ (suc m)) (b : Y ≃ S₊ (suc n))
    (e : J.join X Y ≃ S₊ (suc (suc (suc m + n)))) (f : X → X) (g : Y → Y) →
    via e (J.join→ f g) ≡ via a f · via b g
  product m n {X} {Y} a b e f g = cong (via e) (funExt λ x →
    sym (JM.map-compose (idfun _) g f (idfun _) x))
    ∙ compose _ e (J.join→ f (idfun _)) (J.join→ (idfun _) g)
    ∙ cong₂ _·_ (subst (λ d → (u : J.join X Y ≃ S₊ (suc (suc (suc d)))) →
        via u (J.join→ f (idfun _)) ≡ via a f) (+-comm n m) (λ u → left m (suc n) a b u f) e)
      (right (suc m) n a b e g)
