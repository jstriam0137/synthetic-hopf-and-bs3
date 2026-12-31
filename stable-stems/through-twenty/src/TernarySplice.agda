{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TernarySplice where

-- Apply the extension square in stems 3, 7, 11 and 15.
-- Only the vanishing stems 4 and 12 are needed for lifting.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected
open import SuspendedClasses using (pointed)

private module SphericalCollapseTest where
  -- If the bottom group vanishes in a degree in the excision
  -- range, the projection to the top sphere detects all classes
  -- in that degree. The attaching map is arbitrary.
  open import Cubical.Foundations.Function using (_∘_)
  open import Cubical.Foundations.GroupoidLaws using (rUnit)
  open import Cubical.Data.Nat using (ℕ; suc; _+_)
  open import Cubical.Data.Nat.Properties using (+-comm)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
  open import Cubical.HITs.Susp using (north; south; merid; suspFun)
  import Cubical.HITs.Pushout as P
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; isInIm)
  open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
  open import StemSeven.CellCollapse using (collapse)
  import FibreConeExcision as Ex
  open ST using (∣_∣₂)

  module At (m : ℕ) (d : S₊∙ (3 + m) →∙ S₊∙ (3 + m)) where
    private
      s = 3 + m
      M = P.cofib∙ (fst d)
      inc : S₊∙ s →∙ M
      inc = P.inr , sym (cong P.inr (snd d)) ∙ sym (P.push (ptSn s))
      q : M →∙ S₊∙ (suc s)
      q = collapse , refl

    module Top (n b l : ℕ) (p : s + b ≡ suc n + 1) (r : l + suc b ≡ suc s) where
      private
        module A = Ex.Attachment n s b p (sphereConnected s) inc
          (isConnectedFunSubtr (suc b) l _ (subst (λ k → isConnectedFun k (fst inc)) (sym r)
            (inrConnected (suc s) (λ _ → tt) (fst d) (isConnected→isConnectedFun (suc s) (sphereConnected s)))
            )) using (Y; j; kernel)
        k : S₊∙ (suc s) →∙ A.Y
        fst k north = P.inr (P.inl tt)
        fst k south = P.inl tt
        fst k (merid a i) = (cong (fst A.j) (P.push a) ∙ sym (P.push (fst d a))) i
        snd k = snd A.j

        move : (x : typ M) → fst A.j x ≡ fst k (fst q x)
        move (P.inl _) = refl
        move (P.inr x) = sym (P.push x)
        move (P.push a i) j = compPath-filler (cong (fst A.j) (P.push a)) (sym (P.push (fst d a))) j i

        shift : (x : fst (π'Gr n M)) → fst (π'∘∙Hom n A.j) x ≡
          fst (π'∘∙Hom n k) (fst (π'∘∙Hom n q) x)
        shift = ST.elim (λ _ → ST.isSetPathImplicit) λ u → pointed
          (isConnectedSubtr 3 (2 + m) (subst (λ k → isConnected k (typ A.Y)) (+-comm 3 (2 + m)) (isConnectedCofib s {f = fst inc}
            (inrConnected (suc s) (λ _ → tt) (fst d) (isConnected→isConnectedFun (suc s) (sphereConnected s))))))
          _ _ (funExt (move ∘ fst u))
      abstract
        kernel : (x : fst (π'Gr n M)) → isInKer (π'∘∙Hom n q) x → isInIm (π'∘∙Hom n inc) x
        kernel x h = A.kernel x (shift x ∙ cong (fst (π'∘∙Hom n k)) h
          ∙ IsGroupHom.pres1 (snd (π'∘∙Hom n k)))
        detects : isContr (fst (π'Gr n (S₊∙ s))) → (x y : fst (π'Gr n M)) →
          fst (π'∘∙Hom n q) x ≡ fst (π'∘∙Hom n q) y → x ≡ y
        detects zero a b p = isInjective→isMono (π'∘∙Hom n q) (λ x h →
          T.rec (ST.squash₂ _ _) (λ { (v , t) → sym t
            ∙ cong (fst (π'∘∙Hom n inc)) (isContr→isProp zero v (1π' _))
            ∙ IsGroupHom.pres1 (snd (π'∘∙Hom n inc)) }) (kernel x h)) p

private module TodaExtensionSquare where
  -- Two consecutive brackets with the same middle degree.
  -- Extend a coextension of b over a second Moore space. Evaluating
  -- that extension on the coextension of h produces both a class
  -- in ⟨⟨a,p,b⟩,p,h⟩ and its presentation as ⟨a,p,c⟩, with
  -- E c in ⟨E b,p,h⟩. The top projection controls this passage.
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Foundations.HLevels using (isPropΠ)
  open import Cubical.Data.Nat using (ℕ; suc)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.Relation.Nullary using (¬_)
  open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
  import Cubical.HITs.SetTruncation as S
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; π'-comm; 1π')
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv; isInIm; isInKer)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  open import HigherStems.ScalarComposition using (degree; source-degree; target-degree)
  open import ThreeByThree using (send; Period)
  open import HigherStems.TodaNullVariation using (module SameLeftClass)
  import HigherStems.Toda as Toda
  import HigherStems.TodaNaturality as Natural
  open IsGroupHom
  open S using (∣_∣₂)
  import TodaIndeterminacy

  module Over {n k m : ℕ} (p : ℕ)
    {D : Pointed₀} (a : S₊∙ (suc n) →∙ D) (b : S₊∙ (suc k) →∙ S₊∙ (suc n))
    (h : S₊∙ (suc m) →∙ S₊∙ (suc (suc k))) where
    d = degree n p
    e = degree (suc k) p
    module A = TodaIndeterminacy.Spheres a d b using (module K; module Triple; agree)

    module C = Toda.Bracket (suspMap k b) e h using (Member)
    F = S₊∙ (suc (suc k)) →∙ D
    H = S₊∙ (suc m) →∙ S₊∙ (suc n)
    G = π'Gr (suc m) A.Triple.C
    q = π'∘∙Hom (suc m) A.Triple.projection
    U = π'Gr m (S₊∙ (suc n))

    Result = Σ[ f ∈ F ] Σ[ c ∈ H ] Σ[ z ∈ fst (π'Gr (suc m) D) ]
      A.K.Member ∣ f ∣₂ × Period p U ∣ c ∣₂ × C.Member ∣ suspMap m c ∣₂ ×
      Toda.Bracket.Member f e h z × Toda.Bracket.Member a d c z

    Descent : fst G → Type₀
    Descent y = Σ[ c ∈ H ] (∣ suspMap m c ∣₂ ≡ fst q y) × Period p U ∣ c ∣₂ ×
      (d ∘∙ c ≡ const∙ _ _)

    module At
      (kill : (u : fst (π'Gr (suc k) A.Triple.C)) → Period p (π'Gr (suc k) A.Triple.C) u)
      (inject : (x y : fst G) → fst q x ≡ fst q y → x ≡ y)
      (down : (y : fst G) → T.∥ Descent y ∥₁) where

      private
        module Along (l : A.Triple.Left) (r : A.Triple.Right) where
          A₀ = A.Triple.extension l
          u = A.Triple.coextension r
          f = A₀ ∘∙ u
          module B = TodaIndeterminacy.Spheres u e h using (module K; module Triple; agree)

          abstract
            extend : T.∥ B.Triple.Left ∥₁
            extend = Iso.fun S.PathIdTrunc₀Iso (source-degree (suc k) p u ∙ kill ∣ u ∣₂)

          module Given (s : B.Triple.Left) (t : B.Triple.Right) where
            y = B.Triple.extension s ∘∙ B.Triple.coextension t
            z = ∣ A₀ ∘∙ y ∣₂
            module Post = Natural.Post A₀ u e h using (member)
            module Above = Natural.Post A.Triple.projection u e h using (member)
            module Move = SameLeftClass (A.Triple.projection ∘∙ u) (suspMap k b) e h using (member)
            abstract
              middle : B.K.Member ∣ y ∣₂
              middle = transport (B.agree _) T.∣ s , t , refl ∣₁

              result : Descent ∣ y ∣₂ → Result
              result (c , j , w , t') = f , c , z , transport (A.agree _) T.∣ l , r , refl ∣₁ ,
                w , subst C.Member (sym j) (Move.member (cong ∣_∣₂ (A.Triple.lift r)) _ (Above.member _ middle)) ,
                Post.member _ middle , transport (L.agree _) T.∣ l , t' ,
                  cong (fst (π'∘∙Hom (suc m) A₀)) (inject ∣ L.Triple.coextension t' ∣₂ ∣ y ∣₂ (cong ∣_∣₂ (L.Triple.lift t') ∙ j)) ∣₁
                where
                module L = TodaIndeterminacy.Spheres a d c

          abstract
            solve : e ∘∙ h ≡ const∙ _ _ → T.∥ Result ∥₁
            solve t = T.rec T.squash₁ (λ s → T.map (Given.result s t)
              (down ∣ Given.y s t ∣₂)) extend

      abstract
        splice : ∣ a ∘∙ d ∣₂ ≡ 1π' _ → ∣ d ∘∙ b ∣₂ ≡ 1π' _ → ∣ e ∘∙ h ∣₂ ≡ 1π' _ → T.∥ Result ∥₁
        splice i j t = T.rec2 T.squash₁ (λ l r → T.rec T.squash₁ (Along.solve l r)
          (Iso.fun S.PathIdTrunc₀Iso t)) (Iso.fun S.PathIdTrunc₀Iso i) (Iso.fun S.PathIdTrunc₀Iso j)

open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; π'-comm; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv; isInIm; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import HigherStems.ScalarComposition using (degree; source-degree; target-degree)
open import ThreeByThree using (send; Period)
open import HigherStems.TodaNullVariation using (module SameLeftClass)
import HigherStems.Toda as Toda
import HigherStems.TodaNaturality as Natural
open IsGroupHom
open S using (∣_∣₂)
open import Cubical.Data.Nat using (_+_)
open import StableStems.Range using (module Stem)
open import Cubical.HITs.Susp using (suspFun∙)
open import SuspendedClasses using (normalize)
open import Cubical.Foundations.Equiv using (secEq; invEq)

import MooreTopDesuspension

A = π'Gr 19 (S₊∙ 13)
Z = π'Gr 27 (S₊∙ 13)
K = π'Gr 26 (S₊∙ 20)
L = π'Gr 26 (S₊∙ 16)
H = S₊∙ 27 →∙ S₊∙ 20
C = S₊∙ 27 →∙ S₊∙ 16
F = S₊∙ 20 →∙ S₊∙ 13
private
  module J = SphericalCollapseTest.At 13 (degree 15 3)
  module P = MooreTopDesuspension.At 14 3
module Low = P.InDegree 17 (snd (fst (Stem.step 3 10))) (snd (fst (Stem.step 3 11)))
  using (F; Q; torsion)
module High = P.InDegree 25 (snd (fst (Stem.step 11 2))) (snd (fst (Stem.step 11 3)))

record Letters : Type₀ where
  field
    α : (k : ℕ) → Stem.Representative 3 k
    three : (k : ℕ) → Period 3 (Stem.G 3 k) ∣ α k ∣₂
    nonzero : (k : ℕ) → ¬ (∣ α k ∣₂ ≡ 1π' _)
    step : (k : ℕ) → ∣ suspMap (Stem.index 3 k) (α k) ∣₂ ≡ ∣ α (suc k) ∣₂
  abstract
    ordinary : (k : ℕ) → ∣ suspFun∙ (fst (α k)) ∣₂ ≡ ∣ α (suc k) ∣₂
    ordinary k = cong ∣_∣₂ (normalize (Stem.index 3 k) (α k)) ∙ step k
  a = α 8
  b = α 11
  module Splice (h : H) = TodaExtensionSquare.Over 3 a b h

module Given (u : Letters) (four : isContr (fst (π'Gr 19 (S₊∙ 16))))
  (twelve : isContr (fst (π'Gr 27 (S₊∙ 16)))) where
  open Letters u

  private
    module J₁ = J.Top 19 5 11 refl refl using (detects)
    module J₂ = J.Top 27 13 3 refl refl using (detects)
    E = fst (Stem.step 7 10)
    r = degree 19 3
    scale = π'∘∙Hom 26 r

    abstract
      kill : (x : fst Low.F) → Period 3 Low.F x
      kill x = J₁.detects four _ _ (homPresℤ· Low.Q x (pos 3)
        ∙ Low.torsion x ∙ sym (pres1 (snd Low.Q)))

      start : ∣ a ∘∙ P.d ∣₂ ≡ 1π' _
      start = source-degree 15 3 a ∙ three 8

      next : ∣ P.d ∘∙ b ∣₂ ≡ 1π' _
      next = cong (fst (π'∘∙Hom 18 P.d)) (sym (step 10))
        ∙ target-degree (α 10) 3 ∙ cong (pos 3 ℤ[ π'Gr 18 (S₊∙ 16) ]·_) (step 10)
        ∙ three 11

      scalar : (x : fst K) → fst scale x ≡ pos 3 ℤ[ K ]· x
      scalar x = cong (fst scale) (sym (secEq E x)) ∙ read (invEq E x) ∙ cong (pos 3 ℤ[ K ]·_) (secEq E x)
        where
        read : (v : fst (π'Gr 25 (S₊∙ 19))) → fst scale (fst E v) ≡ pos 3 ℤ[ K ]· fst E v
        read = S.elim (λ _ → S.isSetPathImplicit) λ v → target-degree v 3

  abstract
    splice : (h : H) → Period 3 K ∣ h ∣₂ → T.∥ Splice.Result h ∥₁
    splice h p = Splice.At.splice h kill (J₂.detects twelve) High.down start next (scalar ∣ h ∣₂ ∙ p)
