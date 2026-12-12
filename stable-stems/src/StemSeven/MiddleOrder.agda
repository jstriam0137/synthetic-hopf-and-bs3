{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.MiddleOrder where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
import SyntheticGeometry.Cellular.HomotopyDimension as Dim
import StemSeven.CubeSuspension as S
import StemSeven.ConeFactor as F

private
  module MiddleBoundary where
    -- For two consecutive cells, identify both ways in which the
    -- attaching degree controls the order of the connecting class.
    open import Cubical.Foundations.HLevels using (isOfHLevelPath')
    open import Cubical.Data.Nat using (ℕ; suc)
    open import Cubical.Data.Int.Base using (ℤ; pos)
    open import Cubical.HITs.Sn using (S₊)
    open import Cubical.HITs.Susp using (Susp; north; south; merid)
    open import Cubical.ZCohomology.Properties
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
    open import Cubical.Algebra.AbGroup.Properties using (multₗHom)
    open import StemSeven.CellCollapse
    import StemSeven.ConeBoundary as B

    private
      module Through (n : ℕ) {X : Type₀} (a : S₊ n → X) where
        K = coHomK (suc n)
        module At (g : P.cofib a → K) (p : (x : X) → g (P.inr x) ≡ 0ₖ (suc n)) where
          h : Susp (S₊ n) → K
          h north = g (P.inl tt)
          h south = 0ₖ (suc n)
          h (merid z i) = (cong g (P.push z) ∙ p (a z)) i
          agree : (x : P.cofib a) → g x ≡ h (collapse x)
          agree (P.inl tt) = refl
          agree (P.inr x) = p x
          agree (P.push z i) j = compPath-filler (cong g (P.push z)) (p (a z)) j i

    module On (l : ℕ) {X : Type₀} (a : S₊ (suc l) → X) (d : Dim.Dimension ℓ-zero (suc l) X)
      (w : S₊ (suc (suc l)) → P.cofib a) where
      n = suc l
      k = suc n
      m = suc k
      V = P.cofib a
      W = P.cofib w
      G = coHomGr m W
      v : S₊ k → S₊ k
      v = collapse ∘ w
      module D = B.On n w
      module R = F.Read n
      U : coHom k (S₊ k)
      U = R.u
      open S.On n (S₊ k) using (up)

      private
        abstract
          factor : (g : V → coHomK k) →
            T.∥ Σ[ h ∈ (S₊ k → coHomK k) ] ((x : V) → g x ≡ h (collapse x)) ∥₁
          factor g = T.map (λ p → Through.At.h n a g p , Through.At.agree n a g p)
            (d (λ x → g (P.inr x) ≡ 0ₖ k)
              (λ _ → isConnectedPath k (isConnectedKn n) _ _))

          kernel : (g : V → coHomK k) → fst D.δ ST.∣ g ∘ w ∣₂ ≡ 0ₕ m
          kernel g = cong ST.∣_∣₂ (funExt λ
            { (P.inl tt) → refl
            ; (P.inr x) → sym (Kn→ΩKn+1 k (g x))
            ; (P.push z i) j → Kn→ΩKn+1 k (g (w z)) (i ∧ ~ j) })

        module Boundary (f : W → coHomK m) (e : f (P.inl tt) ≡ 0ₖ m)
          (p : (x : V) → f (P.inr x) ≡ 0ₖ m) where
          edge : (z : S₊ k) → 0ₖ m ≡ 0ₖ m
          edge z = sym e ∙∙ cong f (P.push z) ∙∙ p (w z)
          g : S₊ k → coHomK k
          g z = ΩKn+1→Kn k (edge z)

          square : (z : S₊ k) → PathP (λ i → e i ≡ p (w z) i)
            (cong f (P.push z)) (Kn→ΩKn+1 k (g z))
          square z = subst (λ h → PathP (λ i → e i ≡ p (w z) i) (cong f (P.push z)) h)
            (sym (Iso.sec (Iso-Kn-ΩKn+1 k) (edge z)))
            (doubleCompPath-filler (sym e) (cong f (P.push z)) (p (w z)))

          agree : (x : W) → f x ≡ up g (collapse x)
          agree (P.inl tt) = e
          agree (P.inr x) = p x
          agree (P.push z i) j = square z j i

      abstract
        from-zero : (b : ℕ) → pos b ℤ[ G ]· fst D.δ U ≡ 0ₕ m →
          T.∥ Σ[ y ∈ coHom k (S₊ k) ] coHomFun k v y ≡ pos b ℤ[ R.H ]· U ∥₁
        from-zero b zero = T.rec T.squash₁ (λ { (g , p) → T.map (λ { (h , e) →
          ST.∣ h ∣₂ , cong ST.∣_∣₂ (funExt λ x → sym (e (w x))) ∙ p })
          (factor g) }) (D.exact _ (homPresℤ· D.δ U (pos b) ∙ zero))

        to-zero : (j : ℤ) → coHomFun k v U ≡ j ℤ[ R.H ]· U →
          j ℤ[ G ]· fst D.δ U ≡ 0ₕ m
        to-zero j p = sym (homPresℤ· D.δ U j)
          ∙ cong (fst D.δ) (sym p) ∙ kernel (Tr.∣_∣ₕ ∘ collapse)

        kill-all : (d' : Dim.Dimension ℓ-zero k V) (j : ℤ) →
          j ℤ[ G ]· fst D.δ U ≡ 0ₕ m → (x : coHom m W) → j ℤ[ G ]· x ≡ 0ₕ m
        kill-all d' j p = coHomPointedElim k (P.inl tt) (λ _ → ST.squash₂ _ _)
          λ f e → T.rec (ST.squash₂ _ _) (λ q →
            cong (j ℤ[ G ]·_) (cong ST.∣_∣₂ (funExt (Boundary.agree f e q)))
              ∙ close ST.∣ Boundary.g f e q ∣₂)
            (d' (λ x → f (P.inr x) ≡ 0ₖ m)
              (λ _ → isConnectedPath m (isConnectedKn k) _ _))
          where
          close : (y : coHom k (S₊ k)) → j ℤ[ G ]· fst D.δ y ≡ 0ₕ m
          close y = let c = fst (R.multiple y) in
            cong (j ℤ[ G ]·_) (cong (fst D.δ) (snd (R.multiple y)) ∙ homPresℤ· D.δ U c)
              ∙ homPresℤ· (multₗHom (coHomGroup m W) j) (fst D.δ U) c
              ∙ cong (c ℤ[ G ]·_) p ∙ rUnitℤ· G c

-- The two adjacent skeleta give opposite divisibilities. On the
-- upper skeleton an extension of the collapse sees the exponent.
-- On the lower skeleton the order of the connecting class controls
-- every cohomology class. This determines the degree up to sign.
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Int using (ℤ; abs; pos; _·_)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; isConnectedPathSⁿ; sphereConnected)
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ-gen-by-idfun)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.CellCollapse using (collapse)
import StemSeven.ConeDivisor as Div

import StemSeven.MiddleArithmetic as A

Degree : (n : ℕ) → (S₊∙ (suc n) →∙ S₊∙ (suc n)) → ℕ → Type₀
Degree n f b = Σ[ d ∈ ℤ ] Σ[ p ∈ abs d ≡ b ] ST.∣ f ∣₂ ≡ d ℤ[ F.Read.G n ]· F.Read.v n

Divides : (n : ℕ) → (S₊∙ (suc n) →∙ S₊∙ (suc n)) → ℕ → Type₀
Divides n f b = Σ[ d ∈ ℤ ] Σ[ p ∈ ST.∣ f ∣₂ ≡ d ℤ[ F.Read.G n ]· F.Read.v n ]
  Σ[ k ∈ ℤ ] k · d ≡ pos b

private
  module Via (n : ℕ) {X R : Type₀} (i : X → R)
    (c : isConnectedFun (suc (suc n)) i) where
    m = suc n
    abstract
      reflect : (x : coHom m R) → coHomFun m i x ≡ 0ₕ m → x ≡ 0ₕ m
      reflect = ST.elim (λ _ → isProp→isSet (λ _ _ → funExt λ _ → ST.squash₂ _ _ _ _))
        λ f p → Iso.inv ST.PathIdTrunc₀Iso (T.map (λ q →
          funExt (Iso.inv (elim.isIsoPrecompose i (suc m)
            (λ z → (f z ≡ 0ₖ m) , Tr.isOfHLevelTrunc (suc (suc m)) _ _) c)
            (funExt⁻ q))) (Iso.fun ST.PathIdTrunc₀Iso p))

module On (l : ℕ) {X R : Type₀} (a : S₊ (suc l) → X)
  (dim : Dim.Dimension ℓ-zero (suc l) X) (w : S₊ (2 + l) → P.cofib a)
  (dim' : Dim.Dimension ℓ-zero (2 + l) (P.cofib a))
  (next : S₊ (3 + l) → P.cofib w)
  (r : P.cofib next → S₊ (3 + l))
  (ext : (x : P.cofib w) → r (P.inr x) ≡ collapse x)
  (read : P.cofib next → R) (c : isConnectedFun (5 + l) read)
  (j : ℕ) (chart : GroupEquiv (ℤGroup/ (2 + j)) (coHomGr (3 + l) R))
  (ann : (x : coHom (3 + l) R) → pos (2 + j) ℤ[ coHomGr (3 + l) R ]· x ≡ 0ₕ (3 + l)) where
  private
    module C = MiddleBoundary.On l a dim w
    open C using (n; k; m; U; G; W; v; module D)
    module H = F.Read n
    b = 2 + j
    Z = P.cofib next
    i : W → Z
    i = P.inr
    q : W → R
    q = read ∘ i

    abstract
      covers : isConnectedFun (suc m) q
      covers = isConnectedComp read i (suc m) (isConnectedFunSubtr (suc m) 1 read c)
        (inrConnected (suc m) (λ _ → tt) next (isConnected→isConnectedFun (suc m) (sphereConnected m)))

      kill : (g : Z → coHomK m) → pos b ℤ[ coHomGr m Z ]· ST.∣ g ∣₂ ≡ 0ₕ m
      kill g = cong (pos b ℤ[ coHomGr m Z ]·_) (cong ST.∣_∣₂ (sym (Iso.sec d g)))
        ∙ sym (homPresℤ· (coHomMorph m read) ST.∣ Iso.inv d g ∣₂ (pos b))
        ∙ cong (coHomFun m read) (ann ST.∣ Iso.inv d g ∣₂)
        where
        d : Iso (R → coHomK m) (Z → coHomK m)
        d = elim.isIsoPrecompose read (suc (suc m))
          (λ _ → coHomK m , Tr.isOfHLevelTrunc (suc (suc m))) c

      upper : pos b ℤ[ G ]· fst D.δ U ≡ 0ₕ m
      upper = cong (pos b ℤ[ G ]·_) (cong ST.∣_∣₂ (funExt λ x → cong u (sym (ext x))))
        ∙ sym (homPresℤ· (coHomMorph m i) ST.∣ u ∘ r ∣₂ (pos b))
        ∙ cong (coHomFun m i) (kill (u ∘ r))
        where
        u : S₊ m → coHomK m
        u = S.On.up n (S₊ k) Tr.∣_∣ₕ

      lower-bound : (d : ℤ) → coHomFun k v U ≡ d ℤ[ H.H ]· U →
        (x : coHom m R) → d ℤ[ coHomGr m R ]· x ≡ 0ₕ m
      lower-bound d p x = Via.reflect k q covers _
        (homPresℤ· (coHomMorph m q) x d ∙ C.kill-all dim' d (C.to-zero d p) _)

  abstract
    divides : (p : v (ptSn k) ≡ ptSn k) → T.∥ Divides n (v , p) b ∥₁
    divides p = T.map (λ { (y , eq) →
      let f = v , p
          s = H.factor b f y eq
          d = πₙ'Sⁿ-gen-by-idfun n ST.∣ f ∣₂
      in fst d , snd d , fst s , Div.Sphere.product n (pos b) (fst s) (fst d)
         ST.∣ f ∣₂ (snd s) (snd d) }) (C.from-zero b upper)

    degree : (p : v (ptSn k) ≡ ptSn k) → T.∥ Degree n (v , p) b ∥₁
    degree p = T.map (λ { (d , e , z , eq) →
      d , A.On.exact j _ chart z d eq
        (lower-bound d (cong (fst H.read) e ∙ homPresℤ· H.read H.v d)) , e })
      (divides p)

    pointed : T.∥ Σ[ p ∈ v (ptSn k) ≡ ptSn k ] Degree n (v , p) b ∥₁
    pointed = Tr.rec {n = 1} T.squash₁ (λ p → T.map (p ,_) (degree p))
      (fst (isConnectedSubtr' n 1 (isConnectedPathSⁿ n (v (ptSn k)) (ptSn k))))
