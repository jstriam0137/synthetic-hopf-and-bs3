{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SplitCoefficients where

-- A highly connected classifier with a sufficiently small domain
-- splits at one stage of a system of coefficient approximations.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Foundations.HLevels using (isOfHLevelPath)
open import Cubical.Data.Nat.Base using (ℕ; suc; zero; _+_)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→∘∙)
open import Cubical.Homotopy.Connected using (isConnectedFun; isConnectedPath; isConnectedSubtr'; module elim)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM; isHomogeneousEM)
open import Cubical.Algebra.AbGroup.Base using (AbGroupHom)
open import FiniteApproximations using (Approx)
open import LoopCoefficients
import RefiningSpans

Section : {A B : Type} → (A → B) → Type
Section {A} {B} f = Σ[ g ∈ (B → A) ] ((y : B) → f (g y) ≡ y)

private
  -- Pass a lift of a map through Ω EM back down to EM.
  descend : {U V : Ab} (f : AbGroupHom U V) (n : ℕ) {X : Type} (u : X → EM V n)
    (v : X → typ (Ω (EM∙ U (suc n)))) →
    ((x : X) → fst (Ω→ (map (em (suc n)) f)) (v x) ≡ fst (fst (iso (compare n) V)) (u x)) →
    Σ[ g ∈ (X → EM U n) ] ((x : X) → fst (map (em n) f) (g x) ≡ u x)
  descend {U} {V} f n u v p = g , λ x → sym (retEq b _)
    ∙ cong (invEq b) (cong (λ h → fst h (g x)) (natural (compare n) f)
      ∙ cong (fst (Ω→ (map (em (suc n)) f))) (secEq a (v x)) ∙ p x)
    ∙ retEq b (u x)
    where
    a = fst (iso (compare n) U)
    b = fst (iso (compare n) V)
    g = λ x → invEq a (v x)

  -- The unpointed section can be pointed merely. Its loop gives
  -- a section one degree lower, by homogeneity of the target.
  detect : {U V : Ab} (f : AbGroupHom U V) (n : ℕ) →
    Section (fst (map (em n) f)) → T.∥ Section (fst f) ∥₁
  detect f zero a = T.∣ a ∣₁
  detect {U} {V} f (suc n) (g , p) =
    Tr.rec {n = 1} T.squash₁ (λ q → detect f n (step q))
      (fst (isConnectedPath 1 (isConnectedSubtr' n 2 (isConnectedEM (suc n))) _ _))
    where
    A = EM∙ U (suc n)
    B = EM∙ V (suc n)
    step : g (pt B) ≡ pt A → Section (fst (map (em n) f))
    step q = descend f n (λ z → z) (λ z → fst (Ω→ s) (h z)) (λ z →
      cong (λ a → fst a (h z)) (sym (Ω→∘∙ j s) ∙ cong Ω→ eq)
      ∙ sym (doubleCompPath-filler refl (h z) refl))
      where
      h = fst (fst (iso (compare n) V))
      s : B →∙ A
      s = g , q
      j = map (em (suc n)) f
      eq : j ∘∙ s ≡ idfun∙ B
      eq = →∙Homogeneous≡ (isHomogeneousEM (suc n)) (funExt p)

  split : {U V : Ab} (f : AbGroupHom U V) (n : ℕ) {X : Type}
    (c : X → EM V n) → isConnectedFun (2 + n) c →
    (h : X → EM U n) → ((x : X) → fst (map (em n) f) (h x) ≡ c x) →
    Section (fst (map (em n) f))
  split {U} {V} f n c k h p = g , Iso.inv E λ x →
    cong t (funExt⁻ (Iso.sec D h) x) ∙ p x
    where
    t = fst (map (em n) f)
    D = elim.isIsoPrecompose c (2 + n) (λ _ → EM U n , hLevelEM U n) k
    g = Iso.inv D h
    E = elim.isIsoPrecompose c (2 + n)
      (λ v → (t (g v) ≡ v) , isOfHLevelPath (2 + n) (hLevelEM V n) _ _) k

module At (V : Ab) (frames : RefiningSpans.Frames V) (n : ℕ) where
  open RefiningSpans.Frames frames
  private module L = RefiningSpans.For.At V frames (suc n)

  recover : {X : Type} → Approx (3 + n) X → (u : X → EM V n) →
    isConnectedFun (2 + n) u → T.∥ Σ[ i ∈ Frame ] Section (fst (read i)) ∥₁
  recover small u c = T.rec T.squash₁ (λ { (i , v , p) →
    let g , q = descend (read i) n u v p
    in T.map (i ,_) (detect (read i) n (split (read i) n u c g q)) })
    (L.factor small (λ x → fst (fst (iso (compare n) V)) (u x)))
