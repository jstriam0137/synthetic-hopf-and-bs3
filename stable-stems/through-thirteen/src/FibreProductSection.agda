{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FibreProductSection where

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
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→pres∙; ΩfunExtIso)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'Gr; π'∘∙Hom; IsoΩSphereMap)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
open import CellObstruction using (Null; free; pointed; attach)
import LoopSquare
open ST using (∣_∣₂)
open import Cubical.Data.Sigma using (_×_; ΣPathP)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open IsGroupHom

open import Cubical.Foundations.Transport using (transport⁻Transport; transport⁻)
import ClutchSeven

-- For maps into a fibre, the family of pointed mapping spaces with
-- variable base point is pulled back from the source of the fibration.
-- This lets us test extensions using the projected right arm alone.
module At {B : Pointed₀} (j : S₊∙ 4 →∙ B)
    (connected : isConnected 3 (fiber (fst j) (pt B))) where
  F : Pointed₀
  F = fiber (fst j) (pt B) , north , snd j
  proj : F →∙ S₊∙ 4
  proj = fst , refl
  Y : S₊ 4 → Pointed₀
  Y x = fiber (fst j) (fst j x) , x , refl

  private
    D : S₊ 4 → Type₀
    D x = S₊∙ 7 →∙ Y x
    Z : typ F → Type₀
    Z t = S₊∙ 7 →∙ (typ F , t)
    change : (t : typ F) → Z t ≡ D (fst t)
    change (x , q) i = S₊∙ 7 →∙ (fiber (fst j) (q (~ i)) , x , λ k → q (k ∧ ~ i))

    abstract
      based : {s t : typ F} (a : Z s) (b : Z t) (u : s ≡ t) → fst a ≡ fst b →
        T.∥ PathP (λ i → Z (u i)) a b ∥₁
      based a b u h = Tr.rec T.squash₁ (λ v → T.∣ ΣPathP (h , v) ∣₁)
        (fst (isConnectedPathP 1 {A = λ i → h i north ≡ u i}
          (isConnectedPath 2 connected _ _) (snd a) (snd b)))

  module Left (l : S₊∙ 7 →∙ F) where
    module C = ClutchSeven.Sections Y (transport (change (pt F)) l)

    Product : {n : ℕ} (r : S₊∙ (suc n) →∙ F) → Type₀
    Product {n} r = T.∥ Σ[ m ∈ (S₊ (suc n) → S₊ 7 → typ F) ]
      (m (ptSn (suc n)) ≡ fst l) × ((z : S₊ (suc n)) → m z north ≡ fst r z) ∥₁

    private
      Section : (u : S₊∙ 10 →∙ S₊∙ 4) → Type₀
      Section u = Σ[ a ∈ ((x : S₊ 10) → D (fst u x)) ]
        PathP (λ i → D (snd u i)) (a north) (snd (pt C.total))

      extract : (v : S₊∙ 10 →∙ C.total) → Section (C.p ∘∙ v)
      extract v = (snd ∘ fst v) ,
        subst (λ q → PathP (λ i → D (q i)) (snd (fst v north)) (snd (pt C.total)))
          (rUnit (cong fst (snd v))) (λ i → snd (snd v i))

      read : (r : S₊∙ 10 →∙ F) → Section (proj ∘∙ r) → Product r
      read r (a , h) = T.∣ (λ z → fst (b z)) ,
        ((λ i → fst (transport⁻ (change (snd r i)) (k i)))
          ∙ cong fst (transport⁻Transport (change (pt F)) l)) , (λ z → snd (b z)) ∣₁
        where
        b : (z : S₊ 10) → Z (fst r z)
        b z = transport⁻ (change (fst r z)) (a z)
        k : PathP (λ i → D (fst (snd r i))) (a north) (snd (pt C.total))
        k = subst (λ q → PathP (λ i → D (q i)) (a north) (snd (pt C.total)))
          (sym (rUnit (cong fst (snd r)))) h

    abstract
      into : (r : S₊∙ 7 →∙ F) → Product {6} r →
        isInIm (π'∘∙Hom 6 C.p) ∣ proj ∘∙ r ∣₂
      into r = T.rec T.squash₁ λ { (m , p , q) →
        let b : (z : S₊ 7) → Z (fst r z)
            b z = m z , q z
        in T.map (λ h →
          let v : S₊∙ 7 →∙ C.total
              v = (λ z → fst (fst r z) , transport (change (fst r z)) (b z)) ,
                λ i → fst (snd r i) , transport (change (snd r i)) (h i)
          in ∣ v ∣₂ , refl) (based (b north) l (snd r) p) }

      out : (r : S₊∙ 10 →∙ F) → isInIm (π'∘∙Hom 9 C.p) ∣ proj ∘∙ r ∣₂ → Product {9} r
      out r = T.rec T.squash₁ (λ { (v , t) → get v t })
        where
        get : (v : π' 10 C.total) → fst (π'∘∙Hom 9 C.p) v ≡ ∣ proj ∘∙ r ∣₂ → Product {9} r
        get = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → T.squash₁)) λ u t →
          T.rec T.squash₁ (λ p → read r (subst Section p (extract u)))
            (Iso.fun (ST.PathIdTrunc₀Iso {a = C.p ∘∙ u} {b = proj ∘∙ r}) t)
