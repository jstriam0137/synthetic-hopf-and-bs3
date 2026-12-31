{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module LoopCorrection where

-- Collapsing S¹⁰ in J₂(S¹⁰) is universal for maps out of ΩS¹¹
-- into 22-types that vanish on the bottom sphere. The same collapse
-- extends over the looped suspension unit, with no choice of splitting.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (idEquiv)
open import Cubical.Foundations.Isomorphism using (Iso; invIso; isoToEquiv)
open import Cubical.Foundations.HLevels using (isOfHLevel)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Nat using (+-comm)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
open import Cubical.HITs.Susp using (Susp; north; south; merid; toSuspPointed)
open import Cubical.HITs.Wedge using (fold⋁)
import Cubical.HITs.Pushout as P
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected
open import StemSeven.CellCollapse using (collapse)
import HopfInvariantOne.Geometry.CofiberEquivalence as Change
open import Cubical.Foundations.GroupoidLaws using (assoc; rCancel; lUnit)
open import Cubical.Data.Sigma using (ΣPathP)
open import TwelfthLoopDescent using (Source; Target; inclusion; extend-over)
import WhiteheadComponent
import JamesExact

module Point {A B Z : Pointed₀} (f : A →∙ B) (u : A →∙ Z)
  (v : typ B → typ Z) (p : v ∘ fst f ≡ fst u) where
  private
    t = cong v (snd f)
    s = funExt⁻ p (pt A)
  map : B →∙ Z
  map = v , sym t ∙ s ∙ snd u
  agree : map ∘∙ f ≡ u
  agree = ΣPathP (p , ((assoc t (sym t) (s ∙ snd u)
    ∙ cong (_∙ s ∙ snd u) (rCancel t) ∙ sym (lUnit (s ∙ snd u)))
    ◁ λ i → compPath-filler' s (snd u) (~ i)))

Z = Tr.hLevelTrunc∙ 24 (S₊∙ 20)
unit : S₊∙ 20 →∙ Z
unit = Tr.∣_∣ₕ , refl

module Collapse {A B C : Type₀} {u : A → B} (f : P.cofib u → C) (c : C)
  (p : (b : B) → f (P.inr b) ≡ c) where
  out : Susp A → C
  out north = f (P.inl tt)
  out south = c
  out (merid a i) = (cong f (P.push a) ∙ p (u a)) i

  factor : (x : P.cofib u) → f x ≡ out (collapse x)
  factor (P.inl tt) = refl
  factor (P.inr b) = p b
  factor (P.push a i) j = compPath-filler (cong f (P.push a)) (p (u a)) j i

private
  module J = JamesExact.On 8 using (module M; attach; cf; project)
  sphere = isoToEquiv (invIso (IsoSphereJoin 9 9))
  folded = fold⋁ ∘ J.M.J₂.W
  module Q = Change.Construction (fst J.attach) folded sphere (idEquiv _) (λ _ → refl)
    using (cofiberEquiv)
  read = J.M.read ∘∙ ≃∙map Q.cofiberEquiv

  abstract
    connected : isConnectedFun 24 (fst read)
    connected = isConnectedComp _ _ 24 (isConnectedFunSubtr 24 6 _ J.M.read-connected)
      (isEquiv→isConnected _ (snd (fst Q.cofiberEquiv)) 24)

  module R = J.M.J₂.LoopComparison 10 (sphereConnected 10) (isConnectedSubtr 2 9 (subst (λ k → isConnected k (S₊ 10)) (+-comm 2 9) (sphereConnected 10)))
    using (bottom-is-suspension-unit)
  e₁ = elim.isIsoPrecompose (fst read) 24 (λ _ → typ Z , Tr.isOfHLevelTrunc 24) connected
  module Q₁ = Point read (unit ∘∙ J.project) (Iso.inv e₁ (fst (unit ∘∙ J.project)))
    (Iso.sec e₁ (fst (unit ∘∙ J.project))) using (map)

test : Ω (S₊∙ 11) →∙ Z
test = Q₁.map

private
  module W = WhiteheadComponent.On test using (Null; component)
  Ext = Σ[ v ∈ (Target →∙ Z) ] v ∘∙ inclusion ≡ test

  abstract
    extend : W.Null → Ext
    extend h = Point.map inclusion test (fst a) (snd a) , Point.agree inclusion test (fst a) (snd a)
      where
      a : Σ[ v ∈ (typ Target → typ Z) ] v ∘ fst inclusion ≡ fst test
      a = extend-over (Tr.isOfHLevelTrunc 24) (fst test) (pt Z , h)

    test-read : (x : typ J.cf) → fst test (fst read x) ≡ fst unit (collapse x)
    test-read = funExt⁻ (Iso.sec (elim.isIsoPrecompose (fst read) 24
      (λ _ → typ Z , Tr.isOfHLevelTrunc 24) connected) (fst (unit ∘∙ J.project)))

abstract
  extension : T.∥ Ext ∥₁
  extension = T.map extend (ST.rec (isProp→isSet T.squash₁) T.∣_∣₁ W.component)

  factor : {Y : Pointed₀} (level : isOfHLevel 24 (typ Y)) (f : Source →∙ Y) →
    f ∘∙ toSuspPointed (S₊∙ 10) ≡ const∙ _ _ →
    Σ[ h ∈ (Z →∙ Y) ] h ∘∙ test ≡ f
  factor {Y} level f p = Point.map test f h path , Point.agree test f h path
    where
    module C = Collapse (fst f ∘ fst read) (pt Y)
      (λ b → cong (fst f) (R.bottom-is-suspension-unit b) ∙ cong (λ k → fst k b) p)
    e : Iso (typ Source → typ Y) (typ J.cf → typ Y)
    e = elim.isIsoPrecompose (fst read) 24 (λ _ → typ Y , level) connected
    h : typ Z → typ Y
    h = Tr.rec level C.out
    agree : (x : typ J.cf) → h (fst test (fst read x)) ≡ fst f (fst read x)
    agree x = cong h (test-read x) ∙ sym (C.factor x)
    path : h ∘ fst test ≡ fst f
    path = sym (Iso.ret e (h ∘ fst test)) ∙ cong (Iso.inv e) (funExt agree) ∙ Iso.ret e (fst f)
