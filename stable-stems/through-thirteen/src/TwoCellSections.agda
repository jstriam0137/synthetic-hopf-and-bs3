{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwoCellSections where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Equiv using (fiber; invEq; retEq; secEq)
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv; invIso)
open import Cubical.Foundations.HLevels hiding (extend)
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
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→pres∙; ΩfunExtIso)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'Gr; π'∘∙Hom; IsoΩSphereMap)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
open import CellObstruction using (Null; free; pointed; attach)
import LoopSquare
open ST using (∣_∣₂)

-- A two-cell base gives two families to test. Restrict a class to
-- the fibre over the cone point, continue over the bottom sphere,
-- then compare the continued values along the attaching sphere.
open import Cubical.Foundations.Transport using (subst⁻; substSubst⁻; subst⁻Subst)
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
import Cubical.HITs.Join as J
import SyntheticGeometry.Cellular.HomotopyDimension as Dim
import FibreJoin
import JamesPair

module Over (a : J.join (S₊ 3) (S₊ 3) → S₊ 4)
    (b : a (J.inl (ptSn 3)) ≡ north) where
  X = P.cofib a
  j : S₊ 4 → X
  j = P.inr
  o : X
  o = P.inl tt
  F = fiber j
  M : Type₀ → X → Type₀
  M L x = F x → L
  base : o ≡ j north
  base = P.push (J.inl (ptSn 3)) ∙ cong j b
  e : S₊ 3 → j north ≡ j south
  e x = cong j (merid x)
  axis : o ≡ j south
  axis = base ∙ e (ptSn 3)

  private
    natural : {L R : Type₀} (d : L → R) {x y : X} (p : x ≡ y) (f : M L x) →
      subst (M R) p (d ∘ f) ≡ d ∘ subst (M L) p f
    natural {L} {R} d {x} p f = J (λ y q → subst (M R) q (d ∘ f) ≡ d ∘ subst (M L) q f)
      (substRefl {B = M R} (d ∘ f) ∙ cong (d ∘_) (sym (substRefl {B = M L} f))) p

  module Lower {L : Type₀} (d : L → L)
      (quiet : (r : S₊ 3 → M L o) → Null {Y = M L o} (λ x → d ∘ r x))
      (f : M L o) where
    private
      u = subst (M L) base f
      r : S₊ 3 → M L o
      r x = subst⁻ (M L) axis (subst (M L) (e x) u)

      section : (z : M L o) → ((λ x → d ∘ r x) ≡ (λ _ → z)) → (x : S₊ 4) → M L (j x)
      section z p north = d ∘ u
      section z p south = subst (M L) axis z
      section z p (merid x i) = toPathP {A = λ k → M L (e x k)} {x = d ∘ u} {y = subst (M L) axis z}
        (natural d (e x) u ∙ cong (d ∘_) (sym (substSubst⁻ (M L) axis _))
          ∙ sym (natural d axis (r x)) ∙ cong (subst (M L) axis) (funExt⁻ p x)) i

    abstract
      extend : T.∥ Σ[ s ∈ ((x : S₊ 4) → M L (j x)) ]
        subst (M L) base (d ∘ f) ≡ s north ∥₁
      extend = T.map (λ { (z , p) → section z p , natural d base f }) (quiet r)

  module Upper (B : Pointed₀) (w : typ JamesPair.W → F o) (cw : isConnectedFun 13 w)
      (s : (x : S₊ 4) → M (typ (Ω B)) (j x)) where
    V = typ (Ω B)
    sphere = IsoSphereJoin 3 3
    r : J.join (S₊ 3) (S₊ 3) → M V o
    r x = subst⁻ (M V) (P.push x) (s (a x))
    module K = FibreJoin.Join w cw B (r ∘ Iso.inv sphere)
    open K public using (letter)

    module After {Y : Type₀} (k : typ B → Y) (c : isConnected 18 Y) (h : isOfHLevel 20 Y) where
      Z = k (pt B) ≡ k (pt B)
      d : V → Z
      d = cong k
      private
        whole : (z : M Z o) → ((x : J.join (S₊ 3) (S₊ 3)) → d ∘ r x ≡ z) →
          (x : X) → M Z x
        whole z p (P.inl _) = z
        whole z p (P.inr x) = d ∘ s x
        whole z p (P.push x i) = toPathP {A = λ t → M Z (P.push x t)} {x = z} {y = d ∘ s (a x)}
          (cong (subst (M Z) (P.push x)) (sym (p x))
            ∙ natural d (P.push x) (r x) ∙ cong (d ∘_) (substSubst⁻ (M V) (P.push x) (s (a x)))) i

        restricted : (u : (x : X) → M Z x) → Null (u o)
        restricted u = T.map (λ l → refl , funExt λ { (x , q) →
          (λ i → u (q (~ i)) (x , λ t → q (~ i ∧ t))) ∙ l x })
          (Dim.sphere 4 (λ x → u (j x) (x , refl) ≡ refl) (λ x →
            isConnectedSubtr 5 11 (isConnectedPath 16 (isConnectedPath 17 c _ _) _ _)))

        contract : (u : (x : X) → M Z x) (f : M V o) →
            subst (M V) base f ≡ s north → d ∘ s north ≡ u (j north) → Null (d ∘ f)
        contract u f p t = subst Null (sym path) (restricted u)
          where
          path : d ∘ f ≡ u o
          path = sym (subst⁻Subst (M Z) base _) ∙ cong (subst⁻ (M Z) base)
            (natural d base f ∙ cong (d ∘_) p ∙ t ∙ sym (fromPathP (cong u base)))
            ∙ subst⁻Subst (M Z) base _

      abstract
        finish : Null (k ∘ letter) → (f : M V o) → subst (M V) base f ≡ s north → Null (d ∘ f)
        finish blank f p = T.rec T.squash₁ (λ { (z , t) →
          contract (whole z (λ x → cong (λ q → d ∘ r q) (sym (Iso.ret sphere x))
            ∙ funExt⁻ t (Iso.fun sphere x))) f p refl }) (K.Read.quiet k c h blank)
