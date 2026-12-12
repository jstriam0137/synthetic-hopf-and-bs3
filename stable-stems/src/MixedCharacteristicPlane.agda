{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MixedCharacteristicPlane where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (isoFunInjective)
open import Cubical.Data.Int.Base using (pos; negsuc)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.HITs.Sn.Base using (S₊)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected
  using (isConnectedFun; isConnectedFunSubtr; isConnectedFunCancel'; isConnectedComp; isEquiv→isConnected)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.Algebra.Group.Base using (Group)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; groupEquivPresGen)
import CayleyDicksonPointedProjection as Hopf
import CayleyDicksonProjectiveCofiber as Plane
import CayleyDicksonPlaneExtension as Ext
import BS3TorusCharacteristicClass as C
import ConnectedCohomologyPullback as Conn
import MixedCharacteristicPower as M

module Q = Plane.Q
module Pow = M.On Hopf.projection-pointed
G = coHomGr 4 (Q.HP 2)
u : fst G
u = coHomFun 4 (Q.classifier 2) C.characteristic-class

read : Ext.Extension → fst G
read r = ST.∣ (λ z → M.bottom (r .fst z)) ∣₂

private
  incl : S₊ 4 → Q.HP 2
  incl b = Q.inclusion 1 (Plane.line .fst b)

  -- Both classifiers are highly connected, and the classifier on the
  -- line is the composite through the plane. Cancel before taking H⁴.
  abstract
    inclusion-connected : isConnectedFun 6 (Q.inclusion 1)
    inclusion-connected = isConnectedFunCancel' (Q.inclusion 1) (Q.classifier 2) 6
      (isConnectedFunSubtr 7 5 (Q.classifier 2) (C.S.classifier-connected 2))
      (isConnectedFunSubtr 6 2 (Q.classifier 1) (C.S.classifier-connected 1))

    incl-connected : isConnectedFun 6 incl
    incl-connected = isConnectedComp (Q.inclusion 1) (Plane.line .fst) 6 inclusion-connected
      (isEquiv→isConnected (Plane.line .fst) (Plane.line .snd) 6)

  c2 = Conn.restriction 3 (Q.classifier 2)
    (isConnectedFunSubtr 6 6 (Q.classifier 2) (C.S.classifier-connected 2))
  restriction = Conn.restriction 3 incl incl-connected
  coeff : GroupEquiv G ℤGroup
  coeff = compGroupEquiv restriction (GroupIso→GroupEquiv M.sphere)

  abstract
    on-line : (r : Ext.Extension) → coHomFun 4 incl (read r) ≡ Pow.power-class 8
    on-line r i = ST.∣ (λ b → M.bottom (r .snd b i)) ∣₂

    read-eight : (r : Ext.Extension) → coeff .fst .fst (read r) ≡ pos 8
    read-eight r = cong (M.sphere-read .fst) (on-line r) ∙ Pow.power-coordinate 8

    read-sign : (coeff .fst .fst u ≡ pos 1) ⊎ (coeff .fst .fst u ≡ negsuc 0)
    read-sign = groupEquivPresGen (coHomGr 4 C.S.BS3) C.coordinate C.characteristic-class
      (inl C.class-is-one) (compGroupEquiv c2 coeff)

  read-scalar : ∀ {ℓ} (A : Group ℓ) (k : GroupEquiv A ℤGroup) (v w : fst A)
    → k .fst .fst v ≡ pos 8 → (k .fst .fst w ≡ pos 1) ⊎ (k .fst .fst w ≡ negsuc 0)
    → (v ≡ pos 8 ℤ[ A ]· w) ⊎ (v ≡ negsuc 7 ℤ[ A ]· w)
  read-scalar A k v w p (inl q) = inl (isoFunInjective (equivToIso (k .fst)) v (pos 8 ℤ[ A ]· w)
    (p ∙ sym (homPresℤ· (GroupEquiv→GroupHom k) w (pos 8)
      ∙ cong (pos 8 ℤ[ ℤGroup ]·_) q)))
  read-scalar A k v w p (inr q) = inr (isoFunInjective (equivToIso (k .fst)) v (negsuc 7 ℤ[ A ]· w)
    (p ∙ sym (homPresℤ· (GroupEquiv→GroupHom k) w (negsuc 7)
      ∙ cong (negsuc 7 ℤ[ ℤGroup ]·_) q)))

extension-multiple : (r : Ext.Extension)
  → (read r ≡ pos 8 ℤ[ G ]· u) ⊎ (read r ≡ negsuc 7 ℤ[ G ]· u)
extension-multiple r = read-scalar G coeff (read r) u (read-eight r) read-sign
