{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SuspensionSquare where

-- A comparison with a prescribed class y by an actual pointed square.
-- The forward implication constructs a square with both degrees specified.
-- The reverse implication permits any bottom map and a signed top degree.
open import Cubical.Foundations.Prelude hiding (Square)
open import Cubical.Foundations.Equiv using (_≃_; propBiimpl→Equiv)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _·_)
open import Cubical.Data.Nat.Mod using (_mod_)
open import Cubical.Data.Int.Base using (ℤ; pos; abs)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Relation.Nullary using (¬_; isProp¬)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SetTruncation using (∣_∣₂; ∥_∥₂; PathIdTrunc₀Iso; elim)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; π'-comm)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; GroupHom; IsGroupHom)
open import Cubical.Algebra.Group.Subgroup using (kerGroup)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
import StemSeven.EtaPre as Pre
import StemSeven.TorsionTransfer as Torsion
import MarkedTorsion as M

private
  representative : {X : Type₀} (x : ∥ X ∥₂) → T.∥ Σ[ f ∈ X ] ∣ f ∣₂ ≡ x ∥₁
  representative = elim (λ _ → isProp→isSet T.squash₁) (λ f → T.∣ f , refl ∣₁)

-- Signed degree, with the pointed identity as the positive generator.
Degree : {n : ℕ} → (S₊∙ (suc n) →∙ S₊∙ (suc n)) → ℤ → Type₀
Degree {n} f d = ∣ f ∣₂ ≡ d ℤ[ π'Gr n (S₊∙ (suc n)) ]· ∣ idfun∙ _ ∣₂

module On {m n : ℕ} (h : S₊∙ (suc m) →∙ S₊∙ (suc n)) where
  A = S₊∙ (suc (suc m))
  B = S₊∙ (suc (suc n))
  G = π'Gr (suc m) B
  private module H = GroupStr (snd G)
  Eh = suspMap m h
  x = ∣ Eh ∣₂

  record Square (p : ℕ) (y : fst G) : Type₀ where
    field
      top : A →∙ A
      bottom : B →∙ B
      target : A →∙ B
      realizes : ∣ target ∣₂ ≡ y
      degree : ℤ
      signed : Degree top degree
      unit : ¬ abs degree mod p ≡ 0
      commutes : bottom ∘∙ Eh ≡ target ∘∙ top

  private
    pre = Pre.With.At.by h B
    scale = Torsion.Torsion.scale G (π'-comm m {A = B})
    abstract
      top-action : (u : A →∙ B) (d : A →∙ A) (a : ℤ) → Degree d a →
        ∣ u ∘∙ d ∣₂ ≡ a ℤ[ G ]· ∣ u ∣₂
      top-action u d a e = cong (fst q) e ∙ homPresℤ· q ∣ idfun∙ A ∣₂ a
        ∙ cong (a ℤ[ G ]·_) (cong ∣_∣₂ (∘∙-idˡ u))
        where
        q : GroupHom (π'Gr (suc m) A) G
        q = π'∘∙Hom (suc m) u

      bottom-action : (b : B →∙ B) (k : ℕ) → Degree b (pos k) →
        ∣ b ∘∙ Eh ∣₂ ≡ pos k ℤ[ G ]· x
      bottom-action b k e = cong (fst pre) e ∙ homPresℤ· pre ∣ idfun∙ B ∣₂ (pos k)
        ∙ cong (pos k ℤ[ G ]·_) (cong ∣_∣₂ (∘∙-idʳ Eh))

  module Test (r k : ℕ) (L : GroupHom G G)
    (e : GroupEquiv (ℤGroup/ suc (suc r)) (kerGroup L))
    (killed : fst L (pos k ℤ[ G ]· x) ≡ H.1g)
    (unit-product : (i : Fin (suc (suc r))) → ¬ fst i ≡ 0 →
      ¬ (fst i · k) mod suc (suc r) ≡ 0) where

    module C = M.Chart r G L e
    module R = C.Read (pos k ℤ[ G ]· x) killed
    open R public using (index; computes)
    Survives = ¬ pos k ℤ[ G ]· x ≡ H.1g
    a = pos (fst index · k)

    module Target (y : fst G) (mark : C.marked ≡ pos k ℤ[ G ]· y) where
      Normal = Σ[ s ∈ Square C.p y ] Σ[ _ ∈ Degree (Square.bottom s) (pos k) ] Square.degree s ≡ a

      abstract
        construct : Survives → T.∥ Normal ∥₁
        construct survives = T.rec T.squash₁ (λ { (d , ed) →
          T.rec T.squash₁ (λ { (b , eb) →
          T.rec T.squash₁ (λ { (u , eu) →
          T.map (λ path → record { top = d ; bottom = b ; target = u ; realizes = eu
            ; degree = a ; signed = ed ; unit = unit-product index (λ q → survives (R.zero q))
            ; commutes = path } , eb , refl)
            (Iso.fun PathIdTrunc₀Iso (bottom-action b k eb ∙ R.scaled y k mark
              ∙ sym (top-action u d a ed ∙ cong (a ℤ[ G ]·_) eu))) })
          (representative y) }) (representative (pos k ℤ[ π'Gr (suc n) B ]· ∣ idfun∙ B ∣₂)) })
          (representative (a ℤ[ π'Gr (suc m) A ]· ∣ idfun∙ A ∣₂))

        detects : Square C.p y → Survives
        detects s null = unit (C.detects degree
          (cong (degree ℤ[ G ]·_) (mark ∙ cong (pos k ℤ[ G ]·_) (sym realizes))
            ∙ sym (homPresℤ· (scale k) ∣ target ∣₂ degree)
            ∙ cong (pos k ℤ[ G ]·_) (sym (top-action target top degree signed)
              ∙ cong ∣_∣₂ (sym commutes))
            ∙ sym (homPresℤ· post x (pos k)) ∙ cong (fst post) null ∙ IsGroupHom.pres1 (snd post)))
          where
          open Square s
          post : GroupHom G G
          post = π'∘∙Hom (suc m) bottom

        criterion : Survives ≃ T.∥ Square C.p y ∥₁
        criterion = propBiimpl→Equiv (isProp¬ _) T.squash₁
          (λ s → T.map fst (construct s)) (T.rec (isProp¬ _) detects)
