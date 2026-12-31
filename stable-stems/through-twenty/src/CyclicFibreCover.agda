{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CyclicFibreCover where

-- In a highly connected space with a single cyclic bottom group,
-- spherical vanishing one degree up implies that the generator
-- continues to cover that homotopy group.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Univalence using (ua)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (Susp; Susp∙; suspFun∙; north; south; merid)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv; isInKer; isSurjective)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import SyntheticGeometry.Cellular.EMRecognition using (connected-truncated-model)
open import StemSeven.Cyclic120 using (module Chart)
open import SuspendedClasses using (normalize; step)
open import HopfKernel.AttachmentKernel using (post-surjective; post-injective)
open import CellObstruction using (Null; pointed)
import FibreTransgression
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-comm)
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import TripleCriterion using (higher)
import FibreConeExcision
open IsGroupHom using (pres1)

module On (m n : ℕ) (G : Pointed₀) where
  private
    l = n + (1 + m)
    d = 4 + l
    open FibreTransgression.At m (4 + n) using (cap)
  Vanishes : Type₀ → Type₀
  Vanishes Z = (a b : Z) (r : typ G → a ≡ b) (v : S₊ (1 + d) → typ G) → Null (cap (r ∘ v))

  module Detect (vanish : (A : AbGroup ℓ-zero) → Vanishes (EM A (2 + d)))
    (Y : Pointed₀) (c : isConnected (2 + d) (typ Y)) (f : G →∙ Y) where
    private
      U = Susp∙ (typ Y)
      Z : Pointed₀
      Z = Tr.hLevelTrunc (4 + d) (typ U) , Tr.∣ north ∣ₕ
      t : U →∙ Z
      t = Tr.∣_∣ₕ , refl
      ct : isConnectedFun (4 + d) (fst t)
      ct = elim.isConnectedPrecompose (fst t) (4 + d) (λ P → Tr.elim (λ x → snd (P x)) , λ _ → refl)
      cZ : isConnected (3 + d) (typ Z)
      cZ = isConnectedFun→isConnected (3 + d) (isConnectedFunCancel (fst t) (λ _ → tt) (2 + d)
        (isConnectedFunSubtr (2 + d) 2 (fst t) ct) (isConnected→isConnectedFun (3 + d) (isConnectedSusp (2 + d) c)))
      model = connected-truncated-model d Z cZ (Tr.isOfHLevelTrunc (4 + d))
      zero : Vanishes (typ Z)
      zero = subst Vanishes (ua (fst (snd model))) (vanish (fst model))
      e = step Y d d c ((3 + l) , solveℕ!)

      abstract
        suspended : (v : S₊∙ (1 + d) →∙ G) →
          S.∣ suspFun∙ (fst (f ∘∙ v)) ∣₂ ≡ 1π' (2 + d)
        suspended v = post-injective (1 + d) t (subst (λ z → isConnectedFun z (fst t)) (+-comm 2 (2 + d)) ct) _ (pointed (t ∘∙ suspFun∙ (fst (f ∘∙ v)))
          (subst Null (funExt λ { north → refl ; south → refl ; (merid x i) → refl })
            (zero (fst t north) (fst t south) (λ x → cong (fst t) (merid (fst f x))) (fst v))))

    abstract
      kernel : (x : π' (1 + d) G) → isInKer (π'∘∙Hom d f) x
      kernel = S.elim (λ _ → S.isSetPathImplicit) λ v → sym (retEq (fst e) _)
        ∙ cong (invEq (fst e)) (cong S.∣_∣₂ (sym (normalize d (f ∘∙ v)))
          ∙ suspended v ∙ sym (pres1 (snd e))) ∙ retEq (fst e) _

  H = π'Gr (3 + l) G
  K = π'Gr d G

  private
    module Attach (cg : isConnected (1 + d) (typ G))
      (vanish : (A : AbGroup ℓ-zero) → Vanishes (EM A (2 + d)))
      (e : GroupEquiv (ℤGroup/ 3) H) (w : S₊∙ d →∙ G)
      (g : S.∣ w ∣₂ ≡ Chart.generator 2 H e) where
      cw : isConnectedFun d (fst w)
      cw = isConnectedFunCancel' (fst w) (λ _ → tt) d
        (isConnected→isConnectedFun (1 + d) cg)
        (isConnected→isConnectedFun d (isConnectedSubtr d 1 (sphereConnected d)))
      module C = FibreConeExcision.Attachment d d 2 (solveℕ!) (sphereConnected d)
        w (λ y → isConnectedSubtr' (1 + l) 3 (cw y))
      open C using (Y; j)
      L = π'Gr (3 + l) Y
      i = π'∘∙Hom (3 + l) j
      post = π'∘∙Hom d w
      abstract
        base : isInKer i (Chart.generator 2 H e)
        base = cong (fst i) (sym g)
          ∙ pointed (j ∘∙ w) T.∣ pt Y , funExt (λ x → sym (P.push x)) ∣₁

        collapse : (x : fst H) → isInKer i x
        collapse x = let d = pos (fst (invEq (fst e) x)) in
          cong (fst i) (sym (Chart.generates 2 H e x))
          ∙ homPresℤ· i _ d ∙ cong (d ℤ[ L ]·_) base ∙ rUnitℤ· L d

        connected : isConnected (2 + d) (typ Y)
        connected = higher Y (3 + l) (isConnectedCofib (3 + l) cw) (1π' d , λ y →
          T.rec (S.squash₂ _ _) (λ { (x , q) → sym (collapse x) ∙ q })
            (post-surjective (3 + l) j (subst (λ z → isConnectedFun z (fst j)) (+-comm 1 d) (inrConnected (1 + d) (λ _ → tt) (fst w)
              (isConnected→isConnectedFun (1 + d) (sphereConnected d)))) y))

        covers : isSurjective post
        covers x = C.kernel x (Detect.kernel vanish Y connected j x)

    representative : (x : fst H) → T.∥ Σ[ w ∈ (S₊∙ d →∙ G) ] S.∣ w ∣₂ ≡ x ∥₁
    representative = S.elim (λ _ → isProp→isSet T.squash₁) λ w → T.∣ w , refl ∣₁

  abstract
    covers : isConnected (1 + d) (typ G) → T.∥ GroupEquiv (ℤGroup/ 3) H ∥₁ →
      ((A : AbGroup ℓ-zero) → Vanishes (EM A (2 + d))) →
      T.∥ Σ[ w ∈ (S₊∙ d →∙ G) ] isSurjective (π'∘∙Hom d w) ∥₁
    covers cg chart vanish = T.rec T.squash₁ (λ e →
      T.map (λ { (w , g) → w , Attach.covers cg vanish e w g })
        (representative (Chart.generator 2 H e))) chart
