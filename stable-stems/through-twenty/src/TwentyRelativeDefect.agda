{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module TwentyRelativeDefect where

-- Put the readings for two realizations on the same mapping cone.
-- The result measures their difference by one joint condition on
-- suspended cohomology classes of the input.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)

private module Defect where
  -- Compare the two cohomology classes on a common mapping cone.
  -- Agreement on its base leaves a connecting class. The Sq³ term
  -- on the last coordinate can be absorbed without changing Sq¹.
  open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom; SqRed⁺-natural)
  import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
  import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
  import RelativeFifthSquares as Adem
  import RelativeFifthRow as Row
  open Row using (H)
  open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
  open import Cubical.Homotopy.EilenbergMacLane.Order2 using (+ₖ≡id-ℤ/2)
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
  import Cubical.HITs.SetTruncation as ST

  open IsGroupHom using (pres·; pres1)

  private
    abstract
      two : (Y : Pointed₀) (a : fst (H Y 63)) → AbGroupStr._+_ (snd (H Y 63)) a a ≡ 0ₕ∙ 63
      two Y = ST.elim (λ _ → ST.isSetPathImplicit) λ u₀ →
        cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 63)
          (funExt λ y → +ₖ≡id-ℤ/2 63 (fst u₀ y)))

  module On {A Y : Pointed₀} (p : A →∙ Y) where
    module P = PointedArrow p
    C = P.Cofiber
    module D (n : ℕ) = LES.Sequence p ℤ/2 n
    module T₀ = Row.On A
    module V = Row.On C
    module E = Row.Along p
    open V.Values
    open T₀.Tracks using () renaming (at₀ to b₀; at₂ to b₂; at₃ to b₃; at₅ to b₅)
    private
      module A₃ = AbGroupStr (snd (H A 63))
      module Y₃ = AbGroupStr (snd (H Y 63))
      module C₃ = AbGroupStr (snd (H C 63))
      module C₄ = AbGroupStr (snd (H C 64))
      module Q = Exact.Exact p ℤ/2 62

    base : (n : ℕ) → AbGroupHom (H C n) (H Y n)
    base n = coHomHom∙ n P.quotient

    module Difference (u : V.Values) (x : fst (H Y 60))
      (zero : coHomFun∙ 62 p (SqRed⁺ 60 2 x) ≡ 0ₕ∙ 62)
      (low : isInKer (base 46) (at₀ u))
      (next : isInKer (base 55) (at₂ u))
      (middle : isInKer (base 60) (at₃ u))
      (top : isInKer (base 63) (at₅ u) ⊎ (fst (base 63) (at₅ u) ≡ SqRed⁺ 60 3 x)) where

      Tracks : T₀.Tracks → Type
      Tracks t = (fst (D.connecting 45) (b₀ t) ≡ at₀ u) ×
        (fst (D.connecting 54) (b₂ t) ≡ at₂ u) ×
        (fst (D.connecting 59) (b₃ t) ≡ at₃ u) ×
        (SqRed⁺ 63 1 (fst (D.connecting 62) (b₅ t)) ≡ SqRed⁺ 63 1 (at₅ u))

      private
        last : (z : fst (H C 63)) → isInKer (base 63) z →
          SqRed⁺ 63 1 z ≡ SqRed⁺ 63 1 (at₅ u) →
          T.∥ Σ[ b ∈ fst (H A 62) ] SqRed⁺ 63 1 (fst (D.connecting 62) b) ≡ SqRed⁺ 63 1 (at₅ u) ∥₁
        last z k e = T.map (λ { (v , t) → v , cong (SqRed⁺ 63 1) t ∙ e })
          (D.kernel-quotient-image-connecting 62 z k)

        abstract
          lift-top : T.∥ Σ[ b ∈ fst (H A 62) ] SqRed⁺ 63 1 (fst (D.connecting 62) b) ≡ SqRed⁺ 63 1 (at₅ u) ∥₁
          lift-top = cases top
            where
            Out : Type
            Out = T.∥ Σ[ b ∈ fst (H A 62) ] SqRed⁺ 63 1 (fst (D.connecting 62) b) ≡ SqRed⁺ 63 1 (at₅ u) ∥₁
            use : fst (base 63) (at₅ u) ≡ SqRed⁺ 60 3 x →
              (a : fst (H C 62)) → fst (base 62) a ≡ SqRed⁺ 60 2 x → Out
            use e a t = last (at₅ u C₃.+ SqRed⁺ 62 1 a)
              (pres· (snd (base 63)) (at₅ u) (SqRed⁺ 62 1 a)
                ∙ cong₂ Y₃._+_ (e ∙ Adem.On.third Y x) (SqRed⁺-natural 62 1 P.quotient a ∙ cong (SqRed⁺ 62 1) t)
                ∙ two Y (SqRed⁺ 62 1 (SqRed⁺ 60 2 x)))
              (pres· (snd (SqRed⁺Hom {A = C} 63 1)) (at₅ u) (SqRed⁺ 62 1 a)
                ∙ cong (SqRed⁺ 63 1 (at₅ u) C₄.+_) (Adem.On.twice C a) ∙ C₄.+IdR _)
            cases : isInKer (base 63) (at₅ u) ⊎ (fst (base 63) (at₅ u) ≡ SqRed⁺ 60 3 x) → Out
            cases (inl z) = last (at₅ u) z refl
            cases (inr e) = T.rec T.squash₁ (λ { (a , t) → use e a t })
              (Q.kernel-to-image (SqRed⁺ 60 2 x) zero)

      abstract
        obtain : T.∥ Σ[ t ∈ T₀.Tracks ] Tracks t ∥₁
        obtain = T.rec2 T.squash₁ (λ { (a , s) (b , t) →
          T.rec2 T.squash₁ (λ { (c , h) (d , q) → T.∣ T₀.tracks a b c d , s , t , h , q ∣₁ })
            (D.kernel-quotient-image-connecting 59 (at₃ u) middle) lift-top })
          (D.kernel-quotient-image-connecting 45 (at₀ u) low)
          (D.kernel-quotient-image-connecting 54 (at₂ u) next)

        formula : (t : T₀.Tracks) → Tracks t → fst (D.connecting 63) (T₀.read t) ≡ V.upper u
        formula t (e , f , g , h) = sym (E.connects t) ∙ cong₂ C₄._+_ h
          (λ i → rest (e i) (f i) (g i))
          where
          rest : fst (H C 46) → fst (H C 55) → fst (H C 60) → fst (H C 64)
          rest a b c = SqRed⁺ 60 4 c C₄.+
            (SqRed⁺ 58 6 (SqRed⁺ 56 2 (SqRed⁺ 55 1 b)) C₄.+ (SqRed⁺ 56 8 (SqRed⁺ 55 1 b) C₄.+
            (SqRed⁺ 52 12 (SqRed⁺ 46 6 a) C₄.+ SqRed⁺ 49 15 (SqRed⁺ 46 3 a))))

      module Read {L : AbGroup ℓ-zero} (α : AbGroupHom (H A 63) L)
        (vanish : (y : fst (H Y 63)) → isInKer α (coHomFun∙ 63 p y))
        (r s : fst (H A 63)) (bound : fst (D.connecting 63) (r A₃.+ s) ≡ V.upper u) where
        private
          module B = AbGroupStr (snd L)
          f = D.connecting 63
          abstract
            same : (a b : fst (H A 63)) → fst f a ≡ fst f b → fst α a ≡ fst α b
            same a b e = sym (B.+IdR _) ∙ cong (fst α a B.+_) (sym z)
              ∙ sym (pres· (snd α) a (a A₃.+ b)) ∙ cong (fst α)
                (A₃.+Assoc a a b ∙ cong (A₃._+ b) (two A a) ∙ A₃.+IdL b)
              where
              h : isInKer f (a A₃.+ b)
              h = pres· (snd f) a b ∙ cong (fst f a C₄.+_) (sym e) ∙ sym (pres· (snd f) a a)
                ∙ cong (fst f) (two A a) ∙ pres1 (snd f)
              z : isInKer α (a A₃.+ b)
              z = T.rec (B.is-set _ _) (λ { (v , q) → cong (fst α) (sym q) ∙ vanish v })
                (D.kernel-connecting-image-restriction 63 (a A₃.+ b) h)

        abstract
          joint : (t : T₀.Tracks) → Tracks t → fst α r B.+ fst α s ≡ fst α (T₀.read t)
          joint t m = sym (pres· (snd α) r s) ∙ same (r A₃.+ s) (T₀.read t) (bound ∙ sym (formula t m))

          agree : (t : T₀.Tracks) → Tracks t → isInKer α (T₀.read t) → fst α r ≡ fst α s
          agree t m h = sym (B.+IdR _) ∙ cong (fst α r B.+_) (sym right)
            ∙ B.+Assoc _ _ _ ∙ cong (B._+ fst α s) (joint t m ∙ h) ∙ B.+IdL _
            where
            right : fst α s B.+ fst α s ≡ B.0g
            right = sym (pres· (snd α) s s) ∙ cong (fst α) (two A s) ∙ pres1 (snd α)

open import Cubical.Data.Bool using (Bool)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
open import StableProfiles using (P3)
open import TwentyRelativeDomain using (Q; test)
open import AdamsStage using (Spots; module State)
open import AdamsTerms using (H; module At)
open import TwentyRelativeStage using (module M)
import TwentyRelativeMatch as Match
import RelativeFifthEvaluation as Read
import EvaluateLift
open IsGroupHom using (pres·)

module On (l : Bool) (X : Pointed₀) (o : Spots P3 42 X) where
  open Match.Over l X o using (Y; m; module Pair)
  private
    module B (n : ℕ) = AbGroupStr (snd (H Y n))
    abstract
      cancel : (n : ℕ) (u v : fst (H Y n)) → u ≡ v → B._+_ n u v ≡ 0ₕ∙ n
      cancel n u v e = cong (B._+_ n u) (sym e) ∙ At.red-two Y n u
      reduce : (a b d : fst (H Y 63)) → b ≡ B._+_ 63 a d → B._+_ 63 a b ≡ d
      reduce a b d e = cong (B._+_ 63 a) e ∙ B.+Assoc 63 a a d
        ∙ cong (λ z → B._+_ 63 z d) (At.red-two Y 63 a) ∙ B.+IdL 63 d

  module AtPair (r s : Spots Q 41 Y) (θ : Y →∙ Y) (match : Pair.Matches r s θ)
    {A : Pointed₀} (p : A →∙ Y) (zero : coHomFun∙ 62 p (SqRed⁺ 60 2 ∣ m ∣₂) ≡ 0ₕ∙ 62)
    (x : A →∙ State.S.next Q 41 Y r) (y : A →∙ State.S.next Q 41 Y s)
    (first : State.S.projection Q 41 Y r ∘∙ x ≡ p)
    (second : State.S.projection Q 41 Y s ∘∙ y ≡ θ ∘∙ p) where
    module D = Defect.On p using (module T₀; module V; module D; module Difference; base; C)
    module V = D.V
    module T₀ = D.T₀
    private
      module P = State.S Q 41 Y r using (next; q)
      module R = State.S Q 41 Y s using (next; q)
      module F = Read.Along p (idfun∙ Y) r x (first ∙ sym (∘∙-idʳ p))
      module G = Read.Along p θ s y second
      module K = Pair.Matches r s θ match
      open V.Values
      u = V.plus F.values G.values
      module C₄ = AbGroupStr (snd (H D.C 64))
      module A₃ = AbGroupStr (snd (H A 63))
      m₃ = SqRed⁺ 60 3 ∣ m ∣₂
      f₅ = ∣ r (5 , tt) ∣₂
      g₅ = ∣ s (5 , tt) ∘∙ θ ∣₂
      abstract
        base0 : isInKer (D.base 46) (at₀ u)
        base0 = pres· (snd (D.base 46)) (at₀ F.values) (at₀ G.values)
          ∙ cong₂ (B._+_ 46) (F.restriction (0 , tt) ∙ cong ∣_∣₂ (∘∙-idˡ (r (0 , tt))))
            (G.restriction (0 , tt) ∙ K.row0)
          ∙ At.red-two Y 46 ∣ r (0 , tt) ∣₂

        base2 : isInKer (D.base 55) (at₂ u)
        base2 = pres· (snd (D.base 55)) (at₂ F.values) (at₂ G.values)
          ∙ cong₂ (B._+_ 55) (F.restriction (2 , tt) ∙ cong ∣_∣₂ (∘∙-idˡ (r (2 , tt))))
            (G.restriction (2 , tt) ∙ K.row2)
          ∙ At.red-two Y 55 ∣ r (2 , tt) ∣₂

        base3 : isInKer (D.base 60) (at₃ u)
        base3 = pres· (snd (D.base 60)) (at₃ F.values) (at₃ G.values)
          ∙ cong₂ (B._+_ 60) (F.restriction (3 , tt) ∙ cong ∣_∣₂ (∘∙-idˡ (r (3 , tt))))
            (G.restriction (3 , tt) ∙ K.row3)
          ∙ At.red-two Y 60 ∣ r (3 , tt) ∣₂

        fifth : fst (D.base 63) (at₅ u) ≡ B._+_ 63 f₅ g₅
        fifth = pres· (snd (D.base 63)) (at₅ F.values) (at₅ G.values)
          ∙ cong₂ (B._+_ 63) (F.restriction (5 , tt) ∙ cong ∣_∣₂ (∘∙-idˡ (r (5 , tt)))) (G.restriction (5 , tt))

        base5 : isInKer (D.base 63) (at₅ u) ⊎ (fst (D.base 63) (at₅ u) ≡ m₃)
        base5 = cases K.row5
          where
          cases : (g₅ ≡ f₅) ⊎ (g₅ ≡ B._+_ 63 f₅ m₃) →
            isInKer (D.base 63) (at₅ u) ⊎ (fst (D.base 63) (at₅ u) ≡ m₃)
          cases (inl z) = inl (fifth ∙ cancel 63 f₅ g₅ (sym z))
          cases (inr z) = inr (fifth ∙ reduce f₅ g₅ m₃ z)

    values = u
    module Difference = D.Difference u ∣ m ∣₂ zero base0 base2 base3 base5 using (Tracks; obtain; module Read)

    module Observed (e : fst (H P.next 63)) (h : EvaluateLift.At.Boundary P.q 63 e (M.expression 22 test))
      (e′ : fst (H R.next 63)) (h′ : EvaluateLift.At.Boundary R.q 63 e′ (M.expression 22 test)) where
      first-value = coHomFun∙ 63 x e
      second-value = coHomFun∙ 63 y e′
      private
        abstract
          equation : fst (D.D.connecting 63) (first-value A₃.+ second-value) ≡ V.upper u
          equation = pres· (snd (D.D.connecting 63)) first-value second-value
            ∙ cong₂ C₄._+_ (sym (F.connecting e h)) (sym (G.connecting e′ h′))
            ∙ sym (V.linear F.values G.values)

      module AtTest {L : AbGroup ℓ-zero} (α : AbGroupHom (H A 63) L)
        (kills : (z : fst (H Y 63)) → isInKer α (coHomFun∙ 63 p z)) where
        open Difference.Read α kills first-value second-value equation public using (joint; agree)
