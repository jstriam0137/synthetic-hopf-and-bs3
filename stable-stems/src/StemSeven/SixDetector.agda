{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.SixDetector where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base
open import StemSeven.SeventhLoops
open import StemSeven.CellCollapse

private
  module AdjustNinth where
    -- Cancel the obstruction on the ten-cell by changing the extension
    -- on the nine-cell. An arbitrary choice of orientation is allowed.
    open import Cubical.Foundations.GroupoidLaws using (rUnit; rCancel)
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Data.Nat using (ℕ)
    open import Cubical.Data.Int.Base using (ℤ; pos; negsuc; abs)
    open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; isConnectedPathSⁿ)
    open import Cubical.HITs.Susp using (south)
    import Cubical.HITs.SetTruncation as ST
    import Cubical.HITs.Truncation as Tr
    open import Cubical.Homotopy.Connected
    open import Cubical.Homotopy.Loopspace using (Ω)
    open import Cubical.Homotopy.Group.SuspensionMap using (botᵣIso)
    open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
    open import Cubical.Algebra.Group.Properties using (module GroupTheory)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·-negsuc)
    open import StemSeven.MooreTop using (Degree; D; unit)
    import StemSeven.TorsionTransfer as TT

    private
      G = π'Gr 9 (S₊∙ 7)
      module H = GroupStr (snd G)
      module I' = Read 8
      module Take (c : S₊ 9 → L) where
        send = I'.Along.read (S₊∙ 9) c
        abstract
          formula : (w : S₊∙ 9 →∙ S₊∙ 9) (d : ℤ) → ST.∣ w ∣₂ ≡ d ℤ[ D ]· unit →
            Sphere.value 8 (c ∘ fst w) ≡ d ℤ[ G ]· Sphere.value 8 c
          formula w d e = I'.Along.natural (S₊∙ 9) c w ∙ cong (fst send) e
            ∙ homPresℤ· send unit d ∙ cong (d ℤ[ G ]·_)
              (sym (I'.Along.natural (S₊∙ 9) c (idfun∙ _)))

      adjust : (d : ℤ) (x : fst G) → Σ[ y ∈ fst G ] d ℤ[ G ]· y ≡ pos (abs d) ℤ[ G ]· x
      adjust (pos k) x = x , refl
      adjust (negsuc k) x = H.inv x , ℤ·-negsuc G k (H.inv x)
        ∙ cong H.inv (IsGroupHom.presinv (snd (M.scale (ℕ.suc k))) x) ∙ GroupTheory.invInv G _
        where
        module M = TT.Torsion G (π'-comm 8 {A = S₊∙ 7})

      a = botᵣIso {A = S₊∙ 6} 9
      abstract
        represent : (x : fst G) → T.∥ Σ[ c ∈ (S₊ 9 → L) ] Sphere.value 8 c ≡ x ∥₁
        represent = ST.elim (λ _ → isProp→isSet T.squash₁) λ f →
          T.∣ fst (Iso.inv a f) , I'.pointed (Iso.inv a f) ∙ cong ST.∣_∣₂ (Iso.sec a f) ∣₁

        fix : (w : S₊∙ 9 →∙ S₊∙ 9) → Degree w 5 → (f : S₊ 9 → L) →
          T.∥ Σ[ c ∈ (S₊ 9 → L) ] ((z : S₊ 9) → c (fst w z) ≡ power 5 (f z)) ∥₁
        fix w (d , e , p) f = T.rec T.squash₁ (λ { (c , q) →
          T.map (c ,_) (same 8 (c ∘ fst w) (power 5 ∘ f)
            (Take.formula c w d p ∙ cong (d ℤ[ G ]·_) q ∙ snd z
            ∙ cong (λ n → pos n ℤ[ G ]· Sphere.value 8 f) e ∙ sym (scale 8 5 f))) })
          (represent (fst z))
          where
          z : Σ[ y ∈ fst G ] d ℤ[ G ]· y ≡ pos (abs d) ℤ[ G ]· Sphere.value 8 f
          z = adjust d (Sphere.value 8 f)

        loose : (v : L) → T.∥ v ≡ refl ∥₁
        loose v = Tr.rec T.squash₁ T.∣_∣₁ (fst (isConnectedPath 1
          (isConnectedSubtr 2 5 (isConnectedPathSⁿ 6 (ptSn 7) (ptSn 7))) v refl))

    module On {X : Type₀} (a₈ : S₊ 8 → X) (a₉ : S₊ 9 → P.cofib a₈) where
      w = collapse ∘ a₉
      Extension : (P.cofib a₈ → L) → Type₀
      Extension g = Σ[ h ∈ (P.cofib a₉ → L) ] ((x : X) → h (P.inr (P.inr x)) ≡ power 5 (g (P.inr x)))

      private
        module By (g : P.cofib a₈ → L) (c : S₊ 9 → L)
          (p : (z : S₊ 9) → c (w z) ≡ power 5 (g (a₉ z))) where
          h : P.cofib a₉ → L
          h (P.inl tt) = refl
          h (P.inr x) = power 5 (g x) ∙ sym (c (collapse x))
          h (P.push z i) = (sym (rCancel (power 5 (g (a₉ z))))
            ∙ cong (λ v → power 5 (g (a₉ z)) ∙ sym v) (sym (p z))) i
          restrict : c south ≡ refl → Extension g
          restrict e = h , λ x → cong (λ v → power 5 (g (P.inr x)) ∙ sym v) e ∙ sym (rUnit _)

      abstract
        extend : (p : w (ptSn 9) ≡ ptSn 9) → Degree (w , p) 5 →
          (g : P.cofib a₈ → L) → T.∥ Extension g ∥₁
        extend p d g = T.rec T.squash₁ (λ { (c , e) →
          T.map (By.restrict g c e) (loose (c south)) }) (fix (w , p) d (g ∘ a₉))

-- Extend the suspended six-cell collapse over the next four cells.
-- Two exponent-two groups and a degree-five correction cost a factor
-- of twenty, which leaves a nonzero element of order three detectable.
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.Susp using (toSusp)
open import StemSeven.EnhancedChain
open import StemSeven.CircleExponents using (Exponent)
open import StemSeven.MooreLow using (eight-seven; nine-seven)
open import StemSeven.JamesNine using (module Final)

private
  module Attach (k : ℕ) {X : Type₀} (w : S₊ (suc k) → X) (g : X → L) where
    over : ((z : S₊ (suc k)) → power 2 (g (w z)) ≡ refl) → P.cofib w → L
    over e (P.inl tt) = refl
    over e (P.inr x) = power 2 (g x)
    over e (P.push z i) = e z (~ i)

    abstract
      extend : Exponent 2 (π'Gr (suc k) (S₊∙ 7)) →
        T.∥ Σ[ h ∈ (P.cofib w → L) ] ((x : X) → h (P.inr x) ≡ power 2 (g x)) ∥₁
      extend exp = T.map (λ e → over e , λ _ → refl)
        (Sphere.to-null k (g ∘ w) 2 (exp (Sphere.value k (g ∘ w))))

δ : S₊ 6 → L
δ = toSusp (S₊∙ 6)
times : L → L
times = power 5 ∘ power 2 ∘ power 2

module For (c : Enhanced) where
  open Enhanced c
  X₆ = P.cofib a₅
  X₁₀ = P.cofib a₉
  incl : X₆ → X₁₀
  incl z = P.inr (P.inr (P.inr (P.inr z)))
  Detector = Σ[ f ∈ (X₁₀ → L) ] ((z : X₆) → f (incl z) ≡ times (δ (collapse z)))

  abstract
    exists : T.∥ Detector ∥₁
    exists = T.rec T.squash₁ (λ { (g , p) →
      T.rec T.squash₁ (λ { (h , q) →
      T.rec T.squash₁ (λ { (b , d) →
      T.map (λ { (f , r') → f , λ z → r' (P.inr (P.inr z))
        ∙ cong (power 5) (q (P.inr (P.inr z))
          ∙ cong (power 2) (p (P.inr z) ∙ cong (power 2 ∘ δ) (e₆ z))) })
        (AdjustNinth.On.extend a₈ a₉ b d h) }) (Final.degree-five t) })
      (Attach.extend 7 a₈ g nine-seven) })
      (Attach.extend 6 a₇ (δ ∘ r₆) eight-seven)
