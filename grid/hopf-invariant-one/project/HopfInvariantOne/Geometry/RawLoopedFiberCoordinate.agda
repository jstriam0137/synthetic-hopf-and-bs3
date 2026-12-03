{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.RawLoopedFiberCoordinate where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Equiv using (_≃_; isEquiv; invEquiv; invEq; secEq; compEquiv)
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡; isHomogeneousPath)
open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit; cong-∙; ∙∙lCancel)
open import Cubical.Foundations.Path using (flipSquare)
open import Cubical.HITs.Pushout.Base using (inr; push)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
import HopfInvariantOne.Geometry.CoherentCofiberCounit as Coherent
import HopfInvariantOne.Geometry.CofiberCogapConnectivity as CG
import HopfInvariantOne.Geometry.CofiberCounit as Cone
import HopfInvariantOne.Geometry.EMHomotopyEvaluation as E

module At (Y : Pointed₀) (P : Type₀) (q : typ Y → P) where
  private
    B : Pointed₀
    B = P , q (pt Y)
    f : Y →∙ B
    f = q , refl
    F = fiber∙ f
    module C = Coherent.RawCone (pt F) (fst {B = λ x → q x ≡ pt B}) (pt B) q (λ z → sym (z .snd))
    proj : Ω F →∙ Ω Y
    proj = cong fst , refl
    λ₀ = CG.Cogap.relative-loop proj
    mod = C.loop-cone∙
    pad : Ω B →∙ Ω B
    pad .fst p = refl ∙∙ p ∙∙ refl
    pad .snd = ∙∙lCancel refl
    pad-id : pad ≡ idfun∙ (Ω B)
    pad-id = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ x → sym (rUnit x))
    unpad : (u : typ (Ω (Ω B))) → Ω→ pad .fst u ≡ u
    unpad u = cong (λ h → Ω→ h .fst u) pad-id ∙ cong (λ h → h .fst u) (E.loop-identity (Ω B))
    right : typ (Ω Y) → typ (Cone.PointedArrow.Cofiber proj)
    right = inr
    glue : (α : typ (Ω F)) → pt (Cone.PointedArrow.Cofiber proj) ≡ right (proj .fst α)
    glue = push
    ez : right refl ≡ right refl
    ez = cong right (refl {x = refl {x = pt Y}})
    close : cong (mod .fst) (Cone.PointedArrow.quotient proj .snd) ≡ refl
    close = cong-∙ (mod .fst) ez (sym (glue refl)) ∙ sym (lUnit refl)
    close-tail : cong (mod .fst) (ez ∙ Cone.PointedArrow.quotient proj .snd) ≡ refl
    close-tail = cong-∙ (mod .fst) ez (Cone.PointedArrow.quotient proj .snd) ∙ cong (refl ∙_) close ∙ sym (lUnit refl)
  axis : typ (Ω (Ω B)) → typ (fiber∙ proj)
  axis v .fst i = pt Y , v i
  axis v .snd = refl
  private
    family : typ (Ω Y) → Type₀
    family u = PathP (λ i → q (u i) ≡ pt B) refl refl
    assemble : (u : typ (Ω Y)) → family u → typ (Ω F)
    assemble u v i = u i , v i
    extract : typ (fiber∙ proj) → typ (Ω (Ω B))
    extract (α , p) = subst family p (λ i → α i .snd)
    base : (u : typ (Ω Y)) (p : refl ≡ u) (v : family u) →
      axis (subst family (sym p) v) ≡ (assemble u v , sym p)
    base u p = J (λ u p → (v : family u) → axis (subst family (sym p) v) ≡ (assemble u v , sym p))
      (λ v → cong axis (transportRefl v)) p
  axis-is-equiv : isEquiv axis
  axis-is-equiv = isoToEquiv (iso axis extract (λ { (α , p) → base (cong fst α) (sym p) (λ i → α i .snd) }) (λ v → transportRefl v)) .snd
  abstract
    reads : (v : typ (Ω (Ω B))) → Ω→ mod .fst (λ₀ .fst (axis v)) ≡ sym (flipSquare v)
    reads v = cong (sym (mod .snd) ∙∙_∙∙ mod .snd)
      (cong-∙ (mod .fst) (glue (axis v .fst)) (ez ∙ Cone.PointedArrow.quotient proj .snd)
        ∙ cong (cong (mod .fst) (glue (axis v .fst)) ∙_) close-tail
        ∙ sym (rUnit (cong (pad .fst) (sym (flipSquare v)))))
      ∙ unpad (sym (flipSquare v))
  private
    forward backward : typ (Ω (Ω B)) → typ (Ω (Ω B))
    forward v i j = v j (~ i)
    backward v i j = v (~ j) i
    rotation : typ (Ω (Ω B)) ≃ typ (Ω (Ω B))
    rotation = isoToEquiv (iso forward backward (λ _ → refl) (λ _ → refl))
    iso-axis : typ (Ω (Ω B)) ≃ typ (fiber∙ proj)
    iso-axis = axis , axis-is-equiv
  abstract
    score-is-equiv : isEquiv ((Ω→ mod ∘∙ λ₀) .fst)
    score-is-equiv = subst isEquiv (sym (funExt λ x →
      sym (cong ((Ω→ mod ∘∙ λ₀) .fst) (secEq iso-axis x)) ∙ reads (invEq iso-axis x)))
      (compEquiv (invEquiv iso-axis) rotation .snd)
