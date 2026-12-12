{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=120 #-}
module PowerThirdUnit where

-- The bottom triple suspension unit induces an equivalence on 6-types.
-- Its inverse on that truncation supplies the integral test class.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (toSuspPointed)
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Homotopy.Connected using
  (isConnectedFun; isConnectedFunSubtr; isConnectedComp; isConnectedΩ→; connectedTruncEquiv)
open import Cubical.ZCohomology.Base using (coHomK)

Z = S₊∙ 9
Target = Ω (Ω (Ω Z))

private
  u = toSuspPointed (S₊∙ 6)
  v = toSuspPointed (S₊∙ 7)
  w = toSuspPointed (S₊∙ 8)

  abstract
    invert : {A B : Type₀} (f : A → B) → isConnectedFun 8 f →
      Σ[ g ∈ (B → Tr.hLevelTrunc 8 A) ] ((x : A) → g (f x) ≡ Tr.∣ x ∣ₕ)
    invert f c = (λ y → invEq (connectedTruncEquiv 8 f c) Tr.∣ y ∣ₕ) ,
      λ x → retEq (connectedTruncEquiv 8 f c) Tr.∣ x ∣ₕ

    triple : {A B C D : Pointed₀} (a : A →∙ Ω B) (b : B →∙ Ω C) (c : C →∙ Ω D)
      → isConnectedFun 8 (fst a) → isConnectedFun 9 (fst b) → isConnectedFun 10 (fst c)
      → Σ[ f ∈ (A →∙ Ω (Ω (Ω D))) ] isConnectedFun 8 (fst f)
    triple a b c p q r = (Ω→ (Ω→ c) ∘∙ (Ω→ b ∘∙ a)) ,
      isConnectedComp (fst (Ω→ (Ω→ c))) (fst (Ω→ b ∘∙ a)) 8
        (isConnectedΩ→ 8 (Ω→ c) (isConnectedΩ→ 9 c r))
        (isConnectedComp (fst (Ω→ b)) (fst a) 8 (isConnectedΩ→ 8 b q) p)

    witness : Σ[ f ∈ (S₊∙ 6 →∙ Target) ] isConnectedFun 8 (fst f)
    witness = triple {A = S₊∙ 6} {B = S₊∙ 7} {C = S₊∙ 8} {D = S₊∙ 9} u v w
      (isConnectedFunSubtr 8 4 (fst u) (isConnectedσ 5 {A = S₊∙ 6} (sphereConnected 6)))
      (isConnectedFunSubtr 9 5 (fst v) (isConnectedσ 6 {A = S₊∙ 7} (sphereConnected 7)))
      (isConnectedFunSubtr 10 6 (fst w) (isConnectedσ 7 {A = S₊∙ 8} (sphereConnected 8)))

bottom : S₊∙ 6 →∙ Target
bottom = fst witness

connected : isConnectedFun 8 (fst bottom)
connected = snd witness

read : typ Target → coHomK 6
read = fst (invert (fst bottom) connected)

unit : (x : S₊ 6) → read (fst bottom x) ≡ Tr.∣ x ∣ₕ
unit = snd (invert (fst bottom) connected)
