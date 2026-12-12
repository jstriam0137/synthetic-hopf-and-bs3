{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.NineRunSplit where

-- If the final attachment dies after suspending, the upper cell
-- splits off. Every map to S⁷ then agrees after one more suspension
-- with a map through the previous skeleton, by the fifth stem.
open import Cubical.Foundations.Prelude hiding (Lift)
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Equiv using (_≃_; retEq; invEq)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rCancel; rUnit; lUnit; lCancel; assoc)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; isConnectedPathSⁿ)
open import Cubical.HITs.Susp using (Susp; Susp^'; north; south; merid; suspFun; suspFunComp)
import Cubical.HITs.Pushout as P
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap using (botᵣIso)
open import StemSeven.PairCollapse using (inc; module Under)
open import StemSeven.LowerStableStems using (Fifth)
open import StemSeven.NineRunExcision using (up; quotient; contract)
import StemSeven.NineRunRead as Read

private
  module Interchange {A B : Type₀} (f : A → B) where
    v = suspFun f
    u = inc v
    edge : P.cofib f → u north ≡ u south
    edge (P.inl tt) = sym (P.push north) ∙∙ refl ∙∙ P.push south
    edge (P.inr b) = cong u (merid b)
    edge (P.push a j) i =
      hcomp (λ k → λ { (i = i0) → P.push north (j ∨ k)
                      ; (i = i1) → P.push south (j ∨ k)
                      ; (j = i1) → u (merid (f a) i) })
        (P.push (merid a i) j)

    exchange : Susp (P.cofib f) → P.cofib v
    exchange north = u north
    exchange south = u south
    exchange (merid a i) = edge a i

    under : exchange ∘ suspFun (inc f) ≡ u
    under = funExt λ { north → refl ; south → refl ; (merid b i) → refl }

under : (k : ℕ) {A B : Type₀} (f : A → B) →
  Σ[ q ∈ (Susp^' k (P.cofib f) → P.cofib (up k f)) ] q ∘ up k (inc f) ≡ inc (up k f)
under zero f = idfun _ , refl
under (suc k) f = let q , r = under k f
                      m = Interchange.exchange (up k f)
                  in m ∘ suspFun q ,
                    cong (m ∘_) (sym (suspFunComp q (up k (inc f))) ∙ cong suspFun r)
                    ∙ Interchange.under (up k f)

private
  Ω₈ = Ω (S₊∙ 8)
  abstract
    loops : Fifth → (f : S₊ 12 → typ Ω₈) → T.∥ f ≡ (λ _ → refl) ∥₁
    loops c f = contract 11 {A = Ω₈}
      (isConnectedSubtr 2 6 (isConnectedPathSⁿ 7 (ptSn 8) (ptSn 8))) kill f refl
      where
      k : Iso (π' 12 Ω₈) (π' 13 (S₊∙ 8))
      k = ST.setTruncIso (botᵣIso {A = S₊∙ 7} 12)
      kill : (x : π' 12 Ω₈) → x ≡ 1π' 12
      kill x = sym (Iso.ret k x) ∙ cong (Iso.inv k) (isContr→isProp c _ _) ∙ Iso.ret k _

    cancel : {A : Type₀} {a b : A} (p q : a ≡ b) → p ∙ sym q ≡ refl → p ≡ q
    cancel p q h = rUnit p ∙ cong (p ∙_) (sym (lCancel q)) ∙ assoc p (sym q) q
      ∙ cong (_∙ q) h ∙ sym (lUnit q)

module For {A B : Type₀} (i : A → B) (e : P.cofib i ≃ S₊ 12) where
  private
    extend : (f : B → typ Ω₈) → ((a : A) → f (i a) ≡ refl) → P.cofib i → typ Ω₈
    extend f h (P.inl tt) = refl
    extend f h (P.inr b) = f b
    extend f h (P.push a j) = h a (~ j)

  abstract
    compare : Fifth → (g h : B → S₊ 7) → g ∘ i ≡ h ∘ i → T.∥ suspFun g ≡ suspFun h ∥₁
    compare c g h p =
      let d : B → typ Ω₈
          d b = merid (g b) ∙ sym (merid (h b))
          v = extend d (λ a → cong (λ z → merid z ∙ sym (merid (h (i a)))) (funExt⁻ p a)
            ∙ rCancel _)
      in T.map (λ q → funExt λ
        { north → refl ; south → refl
        ; (merid b j) → λ k → cancel (merid (g b)) (merid (h b))
            (sym (cong v (retEq e (P.inr b))) ∙ funExt⁻ q (fst e (P.inr b))) k j })
        (loops c (v ∘ invEq e))

module Cell {A : Type₀} (f : S₊ 6 → A) where
  i = up 5 (inc f)
  A' = Susp^' 5 A
  B' = Susp^' 5 (P.cofib f)
  Split = T.∥ Σ[ r ∈ (B' → A') ] r ∘ i ≡ idfun _ ∥₁
  private
    module K = For i (quotient 5 (inc f) (Under.sphere f))
    fold : (b : A') → ((a : S₊ 11) → b ≡ up 5 f a) → P.cofib (up 5 f) → A'
    fold b p (P.inl tt) = b
    fold b p (P.inr x) = x
    fold b p (P.push a j) = p a j
  abstract
    split : (b : A') → up 5 f ≡ (λ _ → b) → Split
    split b p = let q , r = under 5 f
                    t = fold b (funExt⁻ (sym p))
                in T.∣ t ∘ q , cong (t ∘_) r ∣₁

    reduce : Fifth → Split → (p : Read.P) (g : B' → S₊ 7) (y : S₊ 13 → B') →
      ((z : S₊ 13 → A') → Read.Null p ((g ∘ i) ∘ z)) → Read.Null p (g ∘ y)
    reduce c s p g y h = T.rec T.squash₁ (λ { (r , eq) → T.map2
      (λ v w → cong (fst p ∘_) (suspFunComp g y ∙ cong (_∘ suspFun y) v
        ∙ sym (suspFunComp (g ∘ i ∘ r) y)) ∙ w)
      (K.compare c g (g ∘ i ∘ r) (sym (cong (λ z → g ∘ i ∘ z) eq))) (h (r ∘ y)) }) s

