{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifthBoundaryBinary where

open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (ΣPathP; _×_)
import Cubical.Data.Sum.Base as Sum
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (north; south; merid; suspFun∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂; ∥_∥₂)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Homotopy.Connected
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import SuspensionComposition using (iterate; raise)
open import HopfLiftDesuspension using (suspend-composite-at)
open import StemSeven.JamesFourth using (E₄; first-onto)
open import SixHopfParity using (module L)
import SixFourthFibre
import EtaAdjointBoundary
import StemSeven.EtaPre as P
import SixJames
import NineHopfRim
import TenImage
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim)
open import Cubical.Data.Sigma using (≡-×)
open import ThreeByThree using (send; Period)
open import HopfCoordinates using (A₈; U; seventeen-eight)
open IsGroupHom

-- Every boundary at the sixth James projection in degree 18
-- desuspends to S⁴. Use triple desuspension on its source and
-- one desuspension on the bottom boundary. The lift factors through
-- π₁₇(S⁸), so it too has period two.
E = suspMapπ'Hom {A = S₊∙ 4} 16
E₅ = suspMapπ'Hom {A = S₊∙ 5} 17

Lift₂ : π' 18 (S₊∙ 5) → Type₀
Lift₂ x = T.∥ Σ[ v ∈ π' 17 (S₊∙ 4) ] Period 2 (π'Gr 16 (S₊∙ 4)) v × (fst E v ≡ x) ∥₁

private
  C₂ = ℤGroup/ 2
  abstract
    bit : (x : fst C₂) → Period 2 C₂ x
    bit = ℤ/2-elim {A = λ i → Period 2 C₂ i} refl refl

    five : (x : fst U) → Period 2 U x
    five ((a , b , c , d) , e) = ≡-× (≡-× (bit a) (≡-× (bit b) (≡-× (bit c) (bit d)))) (bit e)

    two : (x : fst A₈) → Period 2 A₈ x
    two x = T.rec (ST.squash₂ _ _) (λ e →
      cong (pos 2 ℤ[ A₈ ]·_) (sym (secEq (fst e) x))
      ∙ send {n = 2} (GroupEquiv→GroupHom e) (invEq (fst e) x) (five (invEq (fst e) x))) seventeen-eight

  triple = iterate 16 7 3
  A = π'Gr 17 (S₊∙ 5)
  X = S₊∙ 5
  Y = S₊∙ 11
  unit = ∣ idfun∙ Y ∣₂

  repr : {Z : Type₀} (x : ∥ Z ∥₂) → T.∥ Σ[ z ∈ Z ] ∣ z ∣₂ ≡ x ∥₁
  repr = ST.elim (λ _ → isProp→isSet T.squash₁) λ z → T.∣ z , refl ∣₁

  abstract
    onto : (z : π' 20 Y) → T.∥ Σ[ β ∈ (S₊∙ 17 →∙ S₊∙ 8) ] ∣ raise 16 7 3 β ∣₂ ≡ z ∥₁
    onto z = T.rec T.squash₁ (λ { (v , t) → T.rec T.squash₁ (λ { (w , p) →
      T.map (λ { (β , q) → β , cong (fst triple) q ∙ cong (fst (iterate 17 8 2)) p ∙ t })
        (repr w) }) (NineHopfRim.onto v) }) (TenImage.double-onto z)

    pre : (β : S₊∙ 17 →∙ S₊∙ 8) (v : π' 9 X) → Lift₂ (fst (P.With.At.by β X) v)
    pre β v = T.rec T.squash₁ (λ { (x , t) → T.map (λ { (u , r) → ∣ u ∘∙ β ∣₂ ,
      send {n = 2} (π'∘∙Hom 16 u) ∣ β ∣₂ (two ∣ β ∣₂) ,
      cong ∣_∣₂ (suspend-composite-at 7 16 u β) ∙ cong (fst (P.With.At.by β X))
        (cong (fst E₄) r ∙ t) }) (repr x) }) (first-onto v)

  module On (h : SixJames.James) (p : SixJames.Agreement h) where
    open SixFourthFibre.On h p using (module D; module F; module G; mono; i; lift)
    module J = EtaAdjointBoundary.On {X = Y} h
    module B = L.With h D.j (λ _ → refl) 17

    abstract
      kernel₂ : (x : fst A) → isInKer E₅ x → Lift₂ x
      kernel₂ x t = T.rec2 T.squash₁ (λ { (v , r) (z , s) →
        T.rec T.squash₁ (λ { (β , a) → subst (Lift₂) (mono {fst (P.With.At.by β X) v} {x}
          (P.With.commute β D.j v
            ∙ cong (fst (P.With.At.by β F.fib)) r
            ∙ sym (J.natural β unit)
            ∙ cong (fst (J.δ 17)) (cong ∣_∣₂ (∘∙-idˡ (raise 16 7 3 β)) ∙ a)
            ∙ s)) (pre β v) }) (onto z) })
        (lift (fst (J.δ 8) unit))
        (J.exact 17 (fst i x) (B.lower x ∙ cong (fst (L.Source.down 17)) t
          ∙ pres1 (snd (L.Source.down 17))))

abstract
  kernel₂ : (x : fst A) → isInKer E₅ x → Lift₂ x
  kernel₂ x t = T.rec T.squash₁ (λ { (h , p) → On.kernel₂ h p x t }) SixJames.extension
