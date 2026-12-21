{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SingleAttachment where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Equiv using (fiber; invEq; retEq; secEq)
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv; invIso)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (cong-∙; lCancel; lUnit; rUnit; rCancel; assoc)
open import Cubical.Data.Unit using (tt; Unit)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos; abs; ℤ)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
open import Cubical.HITs.Susp using (Susp; Susp∙; north; south; merid; suspFun)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→∘; Ω→pres∙; ΩfunExtIso)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'Gr; π'∘∙Hom; IsoΩSphereMap)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
open import CellObstruction using (Null; free; pointed; attach)
import LoopSquare
open ST using (∣_∣₂)

-- Killing one sphere costs at most one cyclic subgroup on π₁₇ of
-- the loop space. The statement includes the truncation used to
-- extend sections and allows an unpointed attaching map.
open import Cubical.Homotopy.Group.Base using (π'Gr≅πGr; GrIso-πΩ-π)
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ-gen-by-idfun)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Algebra.Group.MorphismProperties using
  (compGroupHom; compGroupIso; invGroupIso; GroupIso→GroupHom)
open import HopfInvariantOne.Geometry.RelativeLoopShift using (loop-fiber-equivalence)
open import HopfInvariantOne.Geometry.CofiberCogapConnectivity using (module Cogap)
open import HopfKernel.AttachmentKernel using (post-surjective; post-injective)
open import SyntheticGeometry.ConnectedCover using (truncation-unit-connected)
open import Cubical.Foundations.Path using (compPathl-cancel)
open IsGroupHom

module At (B : Pointed₀) (c : isConnected 18 (typ B)) (a : S₊ 18 → typ B)
    (b : a (ptSn 18) ≡ pt B) where
  S = S₊∙ 18
  u : S →∙ B
  u = a , b
  module A = Cogap u
  j = A.quotient
  Y = P.cofib∙ a
  Z = Tr.hLevelTrunc 20 (typ Y)
  k : typ B → Z
  k = Tr.∣_∣ₕ ∘ fst j

  private
    ca : isConnectedFun 17 a
    ca = isConnectedFunCancel' a (λ _ → tt) 17
      (isConnected→isConnectedFun 18 c)
      (isConnected→isConnectedFun 17 (isConnectedSubtr 17 2 (sphereConnected 18)))
  abstract
    connected : isConnected 18 Z
    connected = isOfHLevelRespectEquiv 0 (isoToEquiv (Tr.truncOfTruncIso 18 2))
      (isConnectedCofib 16 {f = a} ca)

  D = π'Gr 16 (Ω B)
  private
    module L = π'LES (Ω→ j)
    e = loop-fiber-equivalence 1 j
    r : Ω S →∙ L.fib
    r = ≃∙map e ∘∙ Ω→ A.cogap
    shift = compGroupIso (π'Gr≅πGr 16 (Ω S))
      (compGroupIso (GrIso-πΩ-π {A = S} 16) (invGroupIso (π'Gr≅πGr 17 S)))
    toD = compGroupHom (GroupIso→GroupHom (invGroupIso shift))
      (compGroupHom (π'∘∙Hom 16 r) (L.fib→A 16))

    abstract
      onto : isConnectedFun 18 (fst r)
      onto = isConnectedComp _ _ 18 (isEquiv→isConnected _ (snd (fst e)) 18)
        (isConnectedΩ→ 18 A.cogap (isConnectedFunSubtr 19 15 _
          (A.Connectivity.cogap-connected 18 16 (sphereConnected 18) ca)))

      descend : (w : S₊∙ 17 →∙ Ω B) → Null (λ x → cong k (fst w x)) →
        isInKer (L.A→B 16) ∣ w ∣₂
      descend w blank = post-injective 16 (Ω→ t) (isConnectedΩ→ 19 t (truncation-unit-connected 20)) _
        (pointed (Ω→ t ∘∙ (Ω→ j ∘∙ w)) (T.map (λ { (z , p) →
          (sym (cong Tr.∣_∣ₕ (snd j)) ∙∙ z ∙∙ cong Tr.∣_∣ₕ (snd j)) , funExt λ x →
            sym (Ω→∘ t j (fst w x)) ∙ cong (λ q → sym (snd (t ∘∙ j)) ∙∙ q ∙∙ snd (t ∘∙ j))
              (funExt⁻ p x) ∙ cong (λ r → sym r ∙∙ z ∙∙ r) (sym (rUnit _)) }) blank))
        where
        t : Y →∙ Tr.hLevelTrunc∙ 20 Y
        t = Tr.∣_∣ₕ , refl

  generator = fst toD ∣ idfun∙ S ∣₂
  abstract
    read : (w : S₊∙ 17 →∙ Ω B) → Null (λ x → cong k (fst w x)) →
      T.∥ Σ[ m ∈ ℤ ] ∣ w ∣₂ ≡ m ℤ[ D ]· generator ∥₁
    read w p = T.rec T.squash₁ (λ { (v , t) → T.map (λ { (x , q) →
      let (m , l) = πₙ'Sⁿ-gen-by-idfun 17 (Iso.fun (fst shift) x)
      in m , sym t ∙ cong (fst (L.fib→A 16)) (sym q)
        ∙ cong (fst (compGroupHom (π'∘∙Hom 16 r) (L.fib→A 16))) (sym (Iso.ret (fst shift) x))
        ∙ cong (fst toD) l ∙ homPresℤ· toD ∣ idfun∙ S ∣₂ m })
        (post-surjective 16 r onto v) }) (L.Ker-A→B⊂Im-fib→A 16 _ (descend w p))
