{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module LowMooreBracket where

-- The two nullhomotopies of η ∘ Et and t ∘ Ev yield a map on the
-- suspended cofiber of t and a coextension to the cofiber itself.
-- Keeping the latter desuspended lets us pull the period through γ.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.GroupoidLaws using (rUnit; cong-∙)
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.Susp using (north; south; merid; ΩSuspAdjointIso)
import Cubical.HITs.Pushout as P
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Algebra.Group.Exact using (ker∈im)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow; connecting∙)
open import LowMooreAdjoint
import Puppe

private
  Y = S₊∙ 3
  A = π'Gr 11 Y
  module L = Puppe.Loops Y
  module R = Puppe.Spheres (S₊∙ 2)
  e = GroupEquiv→GroupHom (R.sphere 10)
  d = GroupEquiv→GroupHom (R.sphere 2)
  open IsGroupHom

module On (K : Pointed₀) (η : S Y →∙ Y) (t : S K →∙ Y) (v : S₊∙ 9 →∙ K) where
  module C = PointedArrow t
  module B = L.Sequence t
  Q = C.Cofiber
  top : Q →∙ S (S K)
  top = connecting∙ (fst t)

  record Choice : Type₀ where
    field
      extension : Q →∙ Ω Y
      restrict : extension ∘∙ C.quotient ≡ down η
      γ : S₊∙ 11 →∙ Q
      lift-γ : top ∘∙ γ ≡ s (s v)

    lambda : S Q →∙ Y
    lambda = up extension

    restrict-lambda : lambda ∘∙ s C.quotient ≡ η
    restrict-lambda = sym (natural extension C.quotient) ∙ cong up restrict ∙ cancel η

    μ₃ : S₊∙ 12 →∙ Y
    μ₃ = lambda ∘∙ s γ

    adjoint : down μ₃ ≡ extension ∘∙ γ
    adjoint = cong down (sym (natural extension γ)) ∙ Iso.ret ΩSuspAdjointIso (extension ∘∙ γ)

  private
    module With (p : down η ∘∙ t ≡ const∙ _ _) (q : t ∘∙ s v ≡ const∙ _ _) where
      tail : (x : S₊ 10) → fst t (fst (s v) x) ≡ pt Y
      tail x i = fst (q i) x

      include : typ Y → typ Q
      include = P.inr

      γ : S₊∙ 11 →∙ Q
      fst γ north = P.inl tt
      fst γ south = P.inr (pt Y)
      fst γ (merid x i) = (P.push (fst (s v) x) ∙ cong include (tail x)) i
      snd γ = refl

      abstract
        lift-γ : top ∘∙ γ ≡ s (s v)
        lift-γ = ΣPathP (funExt eq , sym (rUnit refl))
          where
          eq : (x : S₊ 11) → fst top (fst γ x) ≡ fst (s (s v)) x
          eq north = refl
          eq south = refl
          eq (merid x i) j = (cong-∙ (fst top) (P.push (fst (s v) x)) (cong include (tail x))
            ∙ sym (rUnit (merid (fst (s v) x)))) j i

      choice : Choice
      Choice.extension choice = C.specified-extension (down η) p
      Choice.restrict choice = C.specified-extension-codomain (down η) p
      Choice.γ choice = γ
      Choice.lift-γ choice = lift-γ

  abstract
    construct : ∣ η ∘∙ s t ∣₂ ≡ ∣ const∙ _ _ ∣₂ → ∣ t ∘∙ s v ∣₂ ≡ 1π' 10 → PT.∥ Choice ∥₁
    construct p q = PT.rec PT.squash₁ (λ a → PT.map (With.choice a)
      (Iso.fun ST.PathIdTrunc₀Iso q)) (Iso.fun ST.PathIdTrunc₀Iso (lower-null η t p))

  module Period
    (two-η : pos 2 ℤ[ π'Gr 3 Y ]· ∣ η ∣₂ ≡ 1π' 4)
    (kill : (f : S (S (S K)) →∙ Y) → ∣ f ∘∙ s (s (s v)) ∣₂ ≡ 1π' 12)
    (c : Choice) where
    open Choice c
    private
      G = L.H Q
      Z = L.H (S₊∙ 11)
      E = fst (R.sphere 10)
      m = ∣ extension ∣₂

      abstract
        factor : PT.∥ Σ[ u ∈ fst (L.H (S (S K))) ]
          fst B.collapse u ≡ pos 2 ℤ[ G ]· m ∥₁
        factor = ker∈im (B.at-cone _) (homPresℤ· B.restrict m (pos 2)
          ∙ cong (pos 2 ℤ[ L.H Y ]·_) (cong ∣_∣₂ restrict)
          ∙ sym (homPresℤ· d ∣ η ∣₂ (pos 2)) ∙ cong (fst d) two-η ∙ pres1 (snd d))

        zero-top : (u : fst (L.H (S (S K)))) →
          fst (L.pull γ) (fst B.collapse u) ≡ ∣ const∙ _ _ ∣₂
        zero-top = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
          cong ∣_∣₂ (∘∙-assoc g top γ ∙ cong (g ∘∙_) lift-γ
            ∙ sym (cong (_∘∙ s (s v)) (Iso.ret ΩSuspAdjointIso g)))
          ∙ lower-null (up g) (s (s v)) (kill (up g))

        zero-down : fst e (pos 2 ℤ[ A ]· ∣ μ₃ ∣₂) ≡ ∣ const∙ _ _ ∣₂
        zero-down = homPresℤ· e ∣ μ₃ ∣₂ (pos 2)
          ∙ cong (pos 2 ℤ[ Z ]·_) (cong ∣_∣₂ adjoint)
          ∙ sym (homPresℤ· (L.pull γ) m (pos 2))
          ∙ PT.rec (ST.squash₂ _ _) (λ { (v , p) → cong (fst (L.pull γ)) (sym p)
            ∙ zero-top v }) factor

    abstract
      twice : pos 2 ℤ[ A ]· ∣ μ₃ ∣₂ ≡ 1π' 12
      twice = sym (retEq E _) ∙ cong (invEq E) (zero-down ∙ sym (pres1 (snd e))) ∙ retEq E _
