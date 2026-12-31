{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeFreeDomain where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Foundations.Isomorphism using (invIso)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Sigma using (fiberProjIso; ΣPathP)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Cubical.ZCohomology.Properties using (isConnectedKn)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙)
open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)
open import HopfInvariantOne.Geometry.DeloopConnectivity using (connected-sigma)
open import HopfInvariantOne.Geometry.ConnectedCohomology using (module Pullback)
open import HopfInvariantOne.Geometry.ProductCohomologyRange using (module Binary; Product∙; left-inclusion; right-inclusion)
open import AdamsTerms using (H)
open import SuspendedProjectiveClass using (K)
open IsGroupHom

-- A free copy of the slot-five entry z detects the first possible
-- relation above the integral and binary inputs. The actual probe
-- is evaluated along z = 0.
import SphereReductionDomain
module I = SphereReductionDomain.At 50
module J = SphereReductionDomain.At 62

A = Product∙ I.Z (K 51)
R = Product∙ (K 61) J.Z
B = Product∙ A (Product∙ (K 53) R)
L = Product∙ A R

x : B →∙ K 51
x = I.s ∘∙ ((λ e → fst (fst e)) , refl)
v : B →∙ K 51
v = (λ e → snd (fst e)) , refl
z : B →∙ K 53
z = (λ e → fst (snd e)) , refl
w : B →∙ K 61
w = (λ e → fst (snd (snd e))) , refl
s : B →∙ J.Z
s = (λ e → snd (snd (snd e))) , refl
ix : I.Z →∙ B
ix = (λ r → (r , pt (K 51)) , pt (K 53) , pt R) , refl
iv : K 51 →∙ B
iv = (λ r → (pt I.Z , r) , pt (K 53) , pt R) , refl
iz : K 53 →∙ B
iz = (λ r → pt A , r , pt R) , refl
insert : L →∙ B
insert = (λ a → fst a , pt (K 53) , snd a) , refl

abstract
  cB : isConnected 52 (typ B)
  cB = connected-sigma {A = typ A} {B = λ _ → typ (Product∙ (K 53) R)} 52
    (connected-sigma {A = typ I.Z} {B = λ _ → typ (K 51)} 52 (isConnectedKn 50) (λ _ → isConnectedEM 51))
    (λ _ → connected-sigma {A = typ (K 53)} {B = λ _ → typ R} 52
      (isConnectedSubtr 52 2 (isConnectedEM 53))
      (λ _ → connected-sigma {A = typ (K 61)} {B = λ _ → typ J.Z} 52
        (isConnectedSubtr 52 10 (isConnectedEM 61)) (λ _ → isConnectedSubtr 52 12 (isConnectedKn 62))))

  cR : isConnected 62 (typ R)
  cR = connected-sigma {A = typ (K 61)} {B = λ _ → typ J.Z} 62
    (isConnectedEM 61) (λ _ → isConnectedSubtr 62 2 (isConnectedKn 62))

private
  pr : L →∙ A
  pr = fst , refl
  take : A →∙ L
  take = left-inclusion A R
  abstract
    connected : isConnectedFun 62 (fst pr)
    connected y = isConnectedRetractFromIso 62 (invIso (fiberProjIso _ (λ _ → typ R) y)) cR

module Restricted (n : ℕ) (b : 2 + n ≤ 62) (e : 2 + n ≤ 102) where
  private
    module M = Pullback ℤ/2 n pr (isConnectedFun≤ (2 + n) 62 (fst pr) b connected)
      using (cohomology-equivalence)
    module V = Binary ℤ/2 n I.Z (K 51) 50 50 (isConnectedKn 50) (isConnectedEM 51) e using (equivalence)
    h = fst M.cohomology-equivalence
    g = fst V.equivalence
    l = left-inclusion I.Z (K 51)
    r = right-inclusion I.Z (K 51)
    project = coHomFun∙ {G = ℤ/2} n insert
    inverse = coHomFun∙ {G = ℤ/2} n take
    abstract
      section : (u : fst (H A n)) → inverse (fst h u) ≡ u
      section u = Functor.compose ℤ/2 n take pr u ∙ Functor.homotopy ℤ/2 n (pr ∘∙ take) (idfun∙ A)
        (λ _ → refl) u ∙ Functor.identity ℤ/2 n A u
      back : (u : fst (H L n)) → fst h (inverse u) ≡ u
      back u = cong (fst h) (cong inverse (sym (secEq h u)) ∙ section (invEq h u)) ∙ secEq h u
      read : (u : fst (H B n)) → fst g (inverse (project u)) ≡
        (coHomFun∙ n ix u , coHomFun∙ n iv u)
      read u = ΣPathP
        ((cong (coHomFun∙ n l) (Functor.compose ℤ/2 n take insert u) ∙ Functor.compose ℤ/2 n l (insert ∘∙ take) u
          ∙ Functor.homotopy ℤ/2 n ((insert ∘∙ take) ∘∙ l) ix (λ _ → refl) u) ,
         (cong (coHomFun∙ n r) (Functor.compose ℤ/2 n take insert u) ∙ Functor.compose ℤ/2 n r (insert ∘∙ take) u
          ∙ Functor.homotopy ℤ/2 n ((insert ∘∙ take) ∘∙ r) iv (λ _ → refl) u))

  abstract
    determine : (u u′ : fst (H B n)) →
      coHomFun∙ n ix u ≡ coHomFun∙ n ix u′ → coHomFun∙ n iv u ≡ coHomFun∙ n iv u′ →
      coHomFun∙ n insert u ≡ coHomFun∙ n insert u′
    determine u u′ a b = sym (back (project u))
      ∙ cong (fst h) (sym (retEq g _) ∙ cong (invEq g) (read u ∙ ΣPathP (a , b) ∙ sym (read u′)) ∙ retEq g _)
      ∙ back (project u′)
