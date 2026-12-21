{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwelfthLoopTest where

-- The collapse of the bottom cell of J₂(S¹⁰) gives a binary
-- invariant in dimension 22. Its kernel is the suspension image.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.GroupoidLaws using (assoc; rCancel; lUnit)
open import Cubical.Foundations.Equiv using (idEquiv; invEq; secEq)
open import Cubical.Foundations.Isomorphism using (Iso; invIso; isoToEquiv)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
open import Cubical.HITs.Wedge using (fold⋁)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms using
  (GroupEquiv; IsGroupHom; bijIso; isInjective; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (BijectionIsoToGroupEquiv; compGroupEquiv)
open import HopfStable.PositiveHopf using (degree-basis)
open import HopfKernel.AttachmentKernel using (post-injective; post-surjective)
open import StableSecond using (second-stem)
open import SevenFibreHopf using (module Adj)
import HopfInvariantOne.Geometry.CofiberEquivalence as Change
import JamesExact
open IsGroupHom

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
private
  module J = JamesExact.On 8
  module C = J.Degree 21
  module L = Adj (S₊∙ 10) 21
  sphere = isoToEquiv (invIso (IsoSphereJoin 9 9))
  folded = fold⋁ ∘ J.M.J₂.W
  module Q = Change.Construction (fst J.attach) folded sphere (idEquiv _) (λ _ → refl)
  read = J.M.read ∘∙ ≃∙map Q.cofiberEquiv

  opaque
    connected : isConnectedFun 24 (fst read)
    connected = isConnectedComp _ _ 24 (isConnectedFunSubtr 24 6 _ J.M.read-connected)
      (isEquiv→isConnected _ (snd (fst Q.cofiberEquiv)) 24)

    truncated : isConnectedFun 24 (fst unit)
    truncated = elim.isConnectedPrecompose (fst unit) 24
      (λ P → Tr.elim (λ x → P x .snd) , λ _ → refl)

  iso = elim.isIsoPrecompose (fst read) 24 (λ _ → typ Z , Tr.isOfHLevelTrunc 24) connected
  module Test = Point read (unit ∘∙ J.project) (Iso.inv iso (fst (unit ∘∙ J.project)))
    (Iso.sec iso (fst (unit ∘∙ J.project)))

test : Ω (S₊∙ 11) →∙ Z
test = Test.map

integral : GroupEquiv ℤGroup (π'Gr 19 Z)
integral = compGroupEquiv (degree-basis 19) (BijectionIsoToGroupEquiv (bijIso
  (π'∘∙Hom 19 unit) (post-injective 19 unit (isConnectedFunSubtr 22 2 _ truncated))
  (post-surjective 19 unit (isConnectedFunSubtr 21 3 _ truncated))))

binary : GroupEquiv (ℤGroup/ 2) (π'Gr 21 Z)
binary = compGroupEquiv (second-stem 16) (BijectionIsoToGroupEquiv (bijIso
  (π'∘∙Hom 21 unit) (post-injective 21 unit truncated)
  (post-surjective 21 unit (isConnectedFunSubtr 23 1 _ truncated))))

private
  opaque
    commutes : (x : fst (π'Gr 21 J.cf)) →
      fst (π'∘∙Hom 21 test) (fst (π'∘∙Hom 21 read) x) ≡
      fst (π'∘∙Hom 21 unit) (fst (π'∘∙Hom 21 J.project) x)
    commutes = ST.elim (λ _ → ST.isSetPathImplicit) λ u → cong ST.∣_∣₂
      (sym (∘∙-assoc test read u) ∙ cong (_∘∙ u) Test.agree ∙ ∘∙-assoc unit J.project u)

    realize : (x : fst (π'Gr 21 J.cf)) →
      fst L.up (fst (π'∘∙Hom 21 read) x) ≡ fst C.realize x
    realize = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      cong (fst L.up) (cong ST.∣_∣₂ (∘∙-assoc J.M.read (≃∙map Q.cofiberEquiv) u))

E = suspMapπ'Hom {A = S₊∙ 10} 21

opaque
  injective : ((x : fst (π'Gr 21 (S₊∙ 10))) → isInKer E x) → isInjective (π'∘∙Hom 21 test)
  injective zero y p = T.rec (ST.squash₂ _ _) (λ { (v , q) → sym q
    ∙ sym (Iso.ret (fst L.adj) _)
    ∙ cong (fst L.down) (realize v ∙ T.rec (ST.squash₂ _ _) (λ { (x , e) →
      cong (fst C.realize) (sym e) ∙ C.realize-bottom x ∙ zero x })
      (C.exact (6 , refl) v (post-injective 21 unit truncated _
        (sym (commutes v) ∙ cong (fst (π'∘∙Hom 21 test)) q ∙ p))))
    ∙ pres1 (snd L.down) }) (post-surjective 21 read (isConnectedFunSubtr 23 1 _ connected) y)
