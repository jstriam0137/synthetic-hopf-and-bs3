{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module OrdinaryDoubleSuspension where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Transport using (substComposite)
open import Cubical.Foundations.Univalence using (uaβ; ~uaβ)
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneous; →∙Homogeneous≡)
open import Cubical.Data.Int using (pos; abs; isSetℤ)
open import Cubical.Data.Nat.Properties using (snotz)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙; ptSn)
open import Cubical.HITs.Susp using (north; south; merid; toSuspPointed)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom; botᵣIso)
open import Cubical.Homotopy.HopfInvariant.Homomorphism using (GroupHom-HopfInvariant-π')
open import Cubical.Algebra.Group.Morphisms using (isMono)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
import SyntheticGeometry.BS3.Selected.HopfStage as CD
import SyntheticGeometry.BS3.HopfJoin as Hopf
open import Cubical.HITs.Sn.Properties using (sphereConnected)
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
import HopfKernel.Brunerie as Kernel
import HopfInvariantSection as Split
import SuspendedRimSource as Rim
import HopfKernel.WhiteheadSquare as Squares
open Squares.Four using (whitehead-invariant)

private
  F = CD.quaternionic-hopf
  e = ptSn 3
  module Clutch = Hopf.Construction (S₊∙ 3) CD.sphere3-multiply CD.sphere3-unit-left
    CD.sphere3-unit-right (isConnectedSubtr 2 2 (sphereConnected 3))
  left = Clutch.left

  eval : Ω (S₊∙ 4) →∙ S₊∙ 3
  eval = (λ p → subst F p e) , transportRefl e

  homogeneous : isHomogeneous (S₊∙ 3)
  homogeneous a = ua∙ (left a) (CD.sphere3-unit-right a)

  unit = toSuspPointed (S₊∙ 3)

  eval-unit : (a : S₊ 3) → fst eval (fst unit a) ≡ a
  eval-unit a = substComposite F (merid a) (sym (merid e)) e
    ∙ cong (subst F (sym (merid e))) (uaβ (left a) e ∙ CD.sphere3-unit-right a)
    ∙ ~uaβ (left e) a
    ∙ sym (cong (invEq (left e)) (CD.sphere3-unit-left a))
    ∙ retEq (left e) a

  adj = botᵣIso {A = S₊∙ 3} 6
  adj-susp : (f : S₊∙ 6 →∙ S₊∙ 3) → Iso.fun adj (unit ∘∙ f) ≡ suspMap 5 f
  adj-susp f = ΣPathP (funExt (λ { north → refl ; south → refl ; (merid a i) → refl }) , refl)

first = suspMapπ'Hom {A = S₊∙ 3} 5
second = suspMapπ'Hom {A = S₊∙ 4} 6

desuspend : π' 7 (S₊∙ 4) → π' 6 (S₊∙ 3)
desuspend = ST.map (λ g → eval ∘∙ Iso.inv adj g)

desuspend-suspend : (a : π' 6 (S₊∙ 3)) → desuspend (fst first a) ≡ a
desuspend-suspend = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ST.∣_∣₂
  (cong (eval ∘∙_) (cong (Iso.inv adj) (sym (adj-susp f)) ∙ Iso.ret adj (unit ∘∙ f))
    ∙ →∙Homogeneous≡ homogeneous (funExt λ a → eval-unit (fst f a)))

private
  H = GroupHom-HopfInvariant-π' 2
  module W = Kernel.Quaternionic
  module Distinguish = Split.Detect H second W.square
    (λ p → snotz (sym whitehead-invariant ∙ cong abs p)) W.kernel→multiple

  straight-susp : (f : S₊∙ 6 →∙ S₊∙ 3) → Rim.straight f ≡ suspMap 5 f
  straight-susp f k .fst north = north
  straight-susp f k .fst south = merid e (~ k)
  straight-susp f k .fst (merid a i) = compPath-filler (merid (fst f a)) (sym (merid e)) k i
  straight-susp f k .snd = refl

  first-invariant : (a : π' 6 (S₊∙ 3)) → fst H (fst first a) ≡ pos 0
  first-invariant = ST.elim (λ _ → isProp→isSet (isSetℤ _ _)) λ f →
    cong (λ g → fst H ST.∣ g ∣₂) (sym (straight-susp f)) ∙ Rim.invariant-zero f

double-suspension-mono : isMono (compGroupHom first second)
double-suspension-mono {a} {b} p = sym (desuspend-suspend a) ∙ cong desuspend
  (Distinguish.distinguishes (fst first a) (fst first b)
    (first-invariant a) (first-invariant b) p) ∙ desuspend-suspend b
