{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SixthStageGenerator where

-- A indivisible lift from the rim suffices in addition to the
-- bottom sphere. The existence proof takes the literal class
-- 80σ in π₂₃(S¹⁶), which has order three.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Data.Nat using (ℕ; snotz)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; π'-comm)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (Comm; inverse)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import PrimaryVanishing using (Free)
open import PrimaryHeight using (cancel)
open import SphereImageCover using (Covered; Covers)
open import SixthStageBottom using (Span; X; Z; E; i)
open import SixthRimBase using (module M)
import TernaryRelativeImage
import JamesInvariant
import DetectDivision
open IsGroupHom

F = M.Q.fib
V = π'Gr 22 F
H = π'Gr 22 (S₊∙ 6)
K = π'Gr 22 (S₊∙ 16)
G = π'Gr 24 (S₊∙ 7)
E² = compGroupHom E (suspMapπ'Hom {A = S₊∙ 6} 23)
module R = M.InDegree 23
module Δ = JamesInvariant.Loop.On.At M.bottom 22
open Δ public using (δ)
p = M.Q.fib→A 22
Axis = S₊∙ 16 →∙ F
Marked = Covers {X = F} {d = 15} 22 32
Primitive : fst K → Type₀
Primitive w = (z : fst K) → ¬ (w ≡ pos 3 ℤ[ K ]· z)

module At (e : GroupEquiv (ℤGroup/ 240) K)
  (small : Free 3 H) (bottom : Span) where
  private module A = Chart 239 K e
  σ = A.generator
  α = pos 80 ℤ[ K ]· σ

  abstract
    generates : (x : fst K) → Σ[ n ∈ ℕ ] pos n ℤ[ K ]· σ ≡ x
    generates x = fst (invEq (fst e) x) , A.generates x

    indivisible : Primitive α
    indivisible z t = snotz (A.detect 80 (cancel {K} 3 80 (inverse 3 80 2 53 refl) α
      (sym (multiply K σ 3 80) ∙ A.period σ) (cong (pos 80 ℤ[ K ]·_) t
        ∙ sym (multiply K z 80 3) ∙ A.period z)))

    lifts : (v : Axis) (z : fst K) → isInIm δ (fst (π'∘∙Hom 22 v) (pos 80 ℤ[ K ]· z))
    lifts v z = Δ.exact-next _ (small _ (send {n = 3} (compGroupHom (π'∘∙Hom 22 v) p)
      _ (sym (multiply K z 3 80) ∙ A.period z)))

    triple : (v : Axis) (x : fst Z) → fst δ x ≡ fst (π'∘∙Hom 22 v) α →
      isInIm i (pos 12 ℤ[ Z ]· x)
    triple v x t = T.rec T.squash₁ (λ { (a , u) → subst (isInIm i)
      (cong (pos 4 ℤ[ Z ]·_) u ∙ sym (multiply Z x 4 3)) (bottom a) })
      (Δ.exact _ (homPresℤ· δ x (pos 3) ∙ cong (pos 3 ℤ[ V ]·_) t
        ∙ send {n = 3} (π'∘∙Hom 22 v) α (sym (multiply K σ 3 80) ∙ A.period σ)))

  module To {U : Group₀} (c : Comm U) (r : GroupHom G U) where
    private module A₀ = DetectDivision.At U c 3
    module D = A₀.D
    module C = A₀.C
    f = compGroupHom R.realize r
    q = compGroupHom f C.project
    First = (x : fst X) → D.Has (fst r (fst E² x))
    Test = (v : fst Z) → D.Has (fst f v)

    module By (first : First) where
      private
        module B = GroupStr (snd C.Q)
        abstract
          periodic : (x : fst Z) → Period 3 C.Q (fst q x)
          periodic x = sym (homPresℤ· C.project (fst f x) (pos 3)) ∙ C.kills _ T.∣ fst f x , refl ∣₁

          kills : (x : fst Z) → isInKer δ x → isInKer q x
          kills x t = cancel {C.Q} 3 4 (inverse 3 4 1 1 refl) _ (periodic x)
            (sym (homPresℤ· q x (pos 4)) ∙ T.rec (B.is-set _ _) (λ { (a , p) →
              T.rec (B.is-set _ _) (λ { (b , e) → cong (fst q)
                (cong (pos 4 ℤ[ Z ]·_) (sym p) ∙ sym e) ∙ C.kills _
                  (subst D.Has (cong (fst r) (sym (R.realize-bottom (fst E b)))) (first b)) })
                (bottom a) }) (Δ.exact x t))

      abstract
        detect : (v : Axis) → Marked v → (w : fst K) → Primitive w →
          (x : fst Z) → fst δ x ≡ fst (π'∘∙Hom 22 v) w → D.Has (fst f x) → Test
        detect v cov w prim x e a y = C.kernel _ (L.From.vanish w prim x e (C.kills _ a) y)
          where
          module L = TernaryRelativeImage.At δ (π'∘∙Hom 22 v)
            (π'-comm 21 {A = S₊∙ 16}) σ generates 32 80 (inverse 3 32 2 21 refl)
            (inverse 3 80 2 53 refl) cov (lifts v) q periodic kills
