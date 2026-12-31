{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ProbeComparisonLow where

-- The low cohomology kernels of the comparison. The r and v axes
-- separate every low relation except Sq² Sq¹ of the first column.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInjective)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; coHomHom∙; 0ₕ∙; _+ₕ∙_)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom; SqRed⁺-natural)
open import AdamsTerms using (H)
open import SuspendedProjectiveClass using (K)
open import ProbeComparisonColumns using (Y; j; l; bottom)
open import ProbeComparisonLower using (module Lower)
open import ProbeComparisonRanks using (Line; two; three; first; unit)
open import ProbeComparisonBasis using (module Two; module Three; module First; module Unit53)
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
open IsGroupHom
open ST using (∣_∣₂)

u48 : fst (H (K 48) 48)
u48 = ∣ idfun∙ (K 48) ∣₂
u51 : fst (H (K 51) 51)
u51 = ∣ idfun∙ (K 51) ∣₂
u53 : fst (H (K 53) 53)
u53 = ∣ idfun∙ (K 53) ∣₂
top : fst (H (K 51) 54)
top = SqRed⁺ 52 2 (SqRed⁺ 51 1 u51)

module With
  (gen₂ : Two.Basis.Generate)
  (gen₃ : Three.Basis.Generate)
  (gen₁ : First.Basis.Generate)
  (gen₀ : Unit53.Basis.Generate)
  (r53 : ¬ (SqRed⁺ 51 2 (SqRed⁺ 48 3 u48) ≡ 0ₕ∙ 53))
  (r54 : ¬ (SqRed⁺ 51 3 (SqRed⁺ 48 3 u48) ≡ 0ₕ∙ 54))
  (v53 : ¬ (SqRed⁺ 51 2 u51 ≡ 0ₕ∙ 53))
  (v54 : ¬ (SqRed⁺ 53 1 (SqRed⁺ 51 2 u51) ≡ 0ₕ∙ 54))
  (r-first : SqRed⁺ 51 1 (SqRed⁺ 48 3 u48) ≡ 0ₕ∙ 52)
  {X : Pointed₀} (q : X →∙ Y) (r : K 48 →∙ X) (v : K 51 →∙ X)
  (eq : ∣ j ∘∙ (q ∘∙ v) ∣₂ ≡ 0ₕ∙ 51)
  (v-column : coHomFun∙ {G = ℤ/2} 53 (l ∘∙ (q ∘∙ v)) u53 ≡ SqRed⁺ 51 2 u51)
  (r-column : coHomFun∙ {G = ℤ/2} 51 (j ∘∙ (q ∘∙ r)) u51 ≡ SqRed⁺ 48 3 u48) where

  private
    module Step (d : ℕ) where
      module F = Exact.Functor ℤ/2 d using (compose; constant)
      module L = AbGroupStr (snd (H (K 51) d))
      module R = AbGroupStr (snd (H Y d))

      abstract
        right : (x : fst (H Y d)) (a : fst (H (K 51) d)) (b : fst (H (K 53) d)) →
          x ≡ coHomFun∙ d j a +ₕ∙ coHomFun∙ d l b → coHomFun∙ d q x ≡ 0ₕ∙ d →
          coHomFun∙ d (l ∘∙ (q ∘∙ v)) b ≡ 0ₕ∙ d
        right x a b h k = sym (F.compose (q ∘∙ v) l b)
          ∙ sym (L.+IdL _) ∙ cong (_+ₕ∙ coHomFun∙ d (q ∘∙ v) (coHomFun∙ d l b)) (sym vanishes)
          ∙ sym (pres· (snd (coHomHom∙ {G = ℤ/2} d (q ∘∙ v))) (coHomFun∙ d j a) (coHomFun∙ d l b))
          ∙ cong (coHomFun∙ d (q ∘∙ v)) (sym h) ∙ sym (F.compose v q x)
          ∙ cong (coHomFun∙ d v) k ∙ pres1 (snd (coHomHom∙ {G = ℤ/2} d v))
          where
          vanishes : coHomFun∙ d (q ∘∙ v) (coHomFun∙ d j a) ≡ 0ₕ∙ d
          vanishes = T.rec (ST.squash₂ _ _) (λ e → F.compose (q ∘∙ v) j a
            ∙ cong (λ z → coHomFun∙ d z a) e ∙ F.constant (K 51) (K 51) a) (Iso.fun ST.PathIdTrunc₀Iso eq)

        left : (x : fst (H Y d)) (a : fst (H (K 51) d)) (b : fst (H (K 53) d)) →
          x ≡ coHomFun∙ d j a +ₕ∙ coHomFun∙ d l b → coHomFun∙ d q x ≡ 0ₕ∙ d →
          b ≡ 0ₕ∙ d → (x ≡ coHomFun∙ d j a) × (coHomFun∙ d (j ∘∙ (q ∘∙ r)) a ≡ 0ₕ∙ d)
        left x a b h k e = z , sym (F.compose (q ∘∙ r) j a) ∙ cong (coHomFun∙ d (q ∘∙ r)) (sym z)
          ∙ sym (F.compose r q x) ∙ cong (coHomFun∙ d r) k ∙ pres1 (snd (coHomHom∙ {G = ℤ/2} d r))
          where
          z : x ≡ coHomFun∙ d j a
          z = h ∙ cong (coHomFun∙ d j a +ₕ∙_) (cong (coHomFun∙ d l) e
            ∙ pres1 (snd (coHomHom∙ {G = ℤ/2} d l))) ∙ R.+IdR _

    ρ = j ∘∙ (q ∘∙ r)
    ν = l ∘∙ (q ∘∙ v)
    module V = AbGroupStr (snd (H (K 48) 54))
    abstract
      discard₀ : isInjective (coHomHom∙ {G = ℤ/2} 53 ν)
      discard₀ b t = T.rec (ST.squash₂ _ _) (λ
        { (inl z) → z
        ; (inr z) → Empty.rec (v53 (sym v-column ∙ cong (coHomFun∙ {G = ℤ/2} 53 ν) (sym z) ∙ t)) })
        (unit gen₀ b)

      discard₁ : isInjective (coHomHom∙ {G = ℤ/2} 54 ν)
      discard₁ b t = T.rec (ST.squash₂ _ _) (λ
        { (inl z) → z
        ; (inr z) → Empty.rec (v54 (cong (SqRed⁺ 53 1) (sym v-column)
          ∙ sym (SqRed⁺-natural 53 1 ν u53) ∙ cong (coHomFun∙ {G = ℤ/2} 54 ν) (sym z) ∙ t)) })
        (first gen₁ b)

      discard₂ : isInjective (coHomHom∙ {G = ℤ/2} 53 ρ)
      discard₂ a t = T.rec (ST.squash₂ _ _) (λ
        { (inl z) → z
        ; (inr z) → Empty.rec (r53 (cong (SqRed⁺ 51 2) (sym r-column)
          ∙ sym (SqRed⁺-natural 51 2 ρ u51) ∙ cong (coHomFun∙ {G = ℤ/2} 53 ρ) (sym z) ∙ t)) })
        (two gen₂ a)

      restrict-top : coHomFun∙ {G = ℤ/2} 54 ρ top ≡ 0ₕ∙ 54
      restrict-top = SqRed⁺-natural 52 2 ρ (SqRed⁺ 51 1 u51)
        ∙ cong (SqRed⁺ 52 2) (SqRed⁺-natural 51 1 ρ u51 ∙ cong (SqRed⁺ 51 1) r-column ∙ r-first)
        ∙ pres1 (snd (SqRed⁺Hom {A = K 48} 52 2))

      live : ¬ (coHomFun∙ {G = ℤ/2} 54 ρ (SqRed⁺ 51 3 u51) ≡ 0ₕ∙ 54)
      live t = r54 (cong (SqRed⁺ 51 3) (sym r-column) ∙ sym (SqRed⁺-natural 51 3 ρ u51) ∙ t)

      select : (a : fst (H (K 51) 54)) → coHomFun∙ {G = ℤ/2} 54 ρ a ≡ 0ₕ∙ 54 → Line top a
      select a h = T.rec T.squash₁ (λ
        { (inl e) → T.∣ inl e ∣₁
        ; (inr (inl e)) → T.∣ inr e ∣₁
        ; (inr (inr (inl e))) → Empty.rec (live (cong (coHomFun∙ {G = ℤ/2} 54 ρ) (sym e) ∙ h))
        ; (inr (inr (inr e))) → Empty.rec (live (sym (V.+IdL _)
          ∙ cong (_+ₕ∙ coHomFun∙ {G = ℤ/2} 54 ρ (SqRed⁺ 51 3 u51)) (sym restrict-top)
          ∙ sym (pres· (snd (coHomHom∙ {G = ℤ/2} 54 ρ)) top (SqRed⁺ 51 3 u51))
          ∙ cong (coHomFun∙ {G = ℤ/2} 54 ρ) (sym e) ∙ h)) }) (three gen₃ a)

  abstract
    mono : isInjective (coHomHom∙ {G = ℤ/2} 53 q)
    mono x e = finish (Lower.lower 53 (27 , refl) (isConnectedSubtr 55 5 bottom) x)
      where
      finish : (Σ[ a ∈ fst (H (K 51) 53) ] Σ[ b ∈ fst (H (K 53) 53) ]
        x ≡ coHomFun∙ {G = ℤ/2} 53 j a +ₕ∙ coHomFun∙ {G = ℤ/2} 53 l b) → x ≡ 0ₕ∙ 53
      finish (a , b , h) = fst t ∙ cong (coHomFun∙ {G = ℤ/2} 53 j) (discard₂ a (snd t))
        ∙ pres1 (snd (coHomHom∙ {G = ℤ/2} 53 j))
        where
        t : (x ≡ coHomFun∙ {G = ℤ/2} 53 j a) × (coHomFun∙ {G = ℤ/2} 53 ρ a ≡ 0ₕ∙ 53)
        t = Step.left 53 x a b h e (discard₀ b (Step.right 53 x a b h e))

    kernel : (x : fst (H Y 54)) → coHomFun∙ {G = ℤ/2} 54 q x ≡ 0ₕ∙ 54 → Line (coHomFun∙ {G = ℤ/2} 54 j top) x
    kernel x e = finish (Lower.lower 54 (26 , refl) (isConnectedSubtr 56 4 bottom) x)
      where
      finish : (Σ[ a ∈ fst (H (K 51) 54) ] Σ[ b ∈ fst (H (K 53) 54) ]
        x ≡ coHomFun∙ {G = ℤ/2} 54 j a +ₕ∙ coHomFun∙ {G = ℤ/2} 54 l b) → Line (coHomFun∙ {G = ℤ/2} 54 j top) x
      finish (a , b , h) = T.map (λ
        { (inl z) → inl (fst t ∙ cong (coHomFun∙ {G = ℤ/2} 54 j) z ∙ pres1 (snd (coHomHom∙ {G = ℤ/2} 54 j)))
        ; (inr z) → inr (fst t ∙ cong (coHomFun∙ {G = ℤ/2} 54 j) z) }) (select a (snd t))
        where
        t : (x ≡ coHomFun∙ {G = ℤ/2} 54 j a) × (coHomFun∙ {G = ℤ/2} 54 ρ a ≡ 0ₕ∙ 54)
        t = Step.left 54 x a b h e (discard₁ b (Step.right 54 x a b h e))
