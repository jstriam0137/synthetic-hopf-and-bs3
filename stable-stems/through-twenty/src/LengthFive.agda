{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module LengthFive where

-- The first exceptional column at 5 on ΩS⁵. Its coefficient is
-- five, with the normalization fixed integrally by the divided powers.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)

private module ExceptionalGraph where
  -- Mapping a primitive exceptional column into the Eilenberg–Mac Lane
  -- space one degree above it detects the complete residual fibre. The
  -- representing map itself does not depend on the coefficients.

  open import Cubical.Foundations.HLevels
  open import Cubical.HITs.Susp using (Susp∙)
  import GraphTrace

  private module ResidualSubstitution where
    -- Read an exceptional column by a single map out of the suspended
    -- fibre. The map is independent of the test coefficient group.
    open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneous)
    open import Cubical.Data.Bool.Base using (true; false)
    open import Cubical.Data.Nat.Base using (ℕ; _+_)
    open import Cubical.Homotopy.Connected using (isConnected)
    import ResidualRelation
    import ShearComparison

    module For (X : Pointed₀) (c : isConnected 5 (typ (Ω (Susp∙ (typ (Susp∙ (typ X)))))))
      (K : Pointed₀) (μ : K →∙ K) where
      module A = GraphTrace.On X c
      open A using (B; R)
      module D = ResidualRelation.For X c K μ using (module With; T; W)
      open D using (T; W)

      module With (t : typ B → R →∙ K) (v : B →∙ Ω K)
        (link : A.At.A.W.compare K t ≡ Ω→ μ ∘∙ v) where
        module L = D.With t v link using (module At; module Product; Test)
        u : W →∙ T
        u = fst (L.At.total T (idfun∙ T))
        proof : L.Test T (idfun∙ T) u
        proof = snd (L.At.total T (idfun∙ T))

        module Target (Z : Pointed₀) where
          module E = L.At Z using (module M; Test; cone; free; total)
          module G = A.At Z using (module Bounded; C)
          open ShearComparison.Pair T Z
          module Both = L.Product family using (collect; observe)
          private
            module C = ShearComparison.Compare T W L.Test u proof using (module At)
            w : W →∙ Z
            w = fst (E.total (const∙ _ _))
            chosen : L.Test P (pack (idfun∙ T) (const∙ _ _)) (pack u w)
            chosen = Both.collect _ _ (λ { false → proof ; true → snd (E.total (const∙ _ _)) })

            follow : (a : T →∙ P) (b : W →∙ P) → L.Test P a b → E.Test (last a) (last b)
            follow a b p = Both.observe a b p true

          module Check (n : ℕ) (level : isOfHLevel (3 + n) (typ Z)) (small : isGroupoid G.C)
            (eq : isEquiv E.M.code) where
            private
              module See = G.Bounded n level small using (equiv; value)
              e : (T →∙ Z) ≃ (W →∙ Z)
              e = compEquiv (invEquiv E.cone) (compEquiv (E.M.code , eq)
                (compEquiv See.equiv (invEquiv E.free)))

              abstract
                read : (a : T →∙ Z) (b : W →∙ Z) → E.Test a b → fst e a ≡ b
                read a b (p , q , r) = cong (invEq E.free)
                  (cong (λ i → fst See.equiv (E.M.code i))
                    (cong (invEq E.cone) (sym q) ∙ retEq E.cone p)
                    ∙ See.value _ _ r) ∙ retEq E.free b

            abstract
              test : (h : isHomogeneous Z) (op : typ Z → typ Z → typ Z)
                (right : (x : typ Z) → op x (pt Z) ≡ x)
                (left : (a : typ Z) → isEquiv (op a))
                (shift : (a : typ Z) → isEquiv (λ x → op x a)) →
                isEquiv (λ (f : T →∙ Z) → f ∘∙ u)
              test h op r l s = C.At.theorem Z h op r l s w chosen follow e read

  open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
  open import Cubical.Algebra.AbGroup.Base using (AbGroup)
  open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr')
  open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; hLevelEM)
  open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (_+ₖ_; lUnitₖ; rUnitₖ)
  open import Cubical.Homotopy.EilenbergMacLane.Properties using
    (EM≃ΩEM+1∙; isHomogeneousEM; isConnectedEM)
  open import ColumnShift using (Connected; Component; move)
  open import TruncationColumn using (to-set)
  import ResidualColumn

  import ResidualCode

  module At (X : Pointed₀) (c : isConnected 5 (typ (Ω (Susp∙ (typ (Susp∙ (typ X)))))))
    (K : Pointed₀) (μ : K →∙ K) where
    module A = GraphTrace.On X c
    open A using (B; R)

    module With (t : typ B → R →∙ K) (v : B →∙ Ω K)
      (link : A.At.A.W.compare K t ≡ Ω→ μ ∘∙ v) where
      module U = ResidualSubstitution.For X c K μ using (module D; module With)
      module V = U.With t v link using (module Target; u)
      module C = ResidualCode.For.With X c K μ t v link using (module Into)
      open V using (u) public
      open U.D using (T; W) public

      module Row (n : ℕ) (H : AbGroup ℓ-zero) where
        Y = EM∙ H (suc n)
        Z = EM∙ H (2 + n)
        module D = C.Into Y using (left; right)
        private
          op : typ Z → typ Z → typ Z
          op = _+ₖ_ {G = H} {n = 2 + n}
          conn : Connected (typ Z)
          conn = to-set (isConnectedSubtr' (suc n) 2 (isConnectedEM {G' = H} (2 + n)))
          left : (x : typ Z) → isEquiv (op x)
          left = move conn (pt Z) (λ x → isEquiv (op x)) (λ _ → isPropIsEquiv _)
            (subst isEquiv (sym (funExt (lUnitₖ {G = H} (2 + n)))) (snd (idEquiv _)))
          right : (x : typ Z) → isEquiv (λ y → op y x)
          right = move conn (pt Z) (λ x → isEquiv (λ y → op y x)) (λ _ → isPropIsEquiv _)
            (subst isEquiv (sym (funExt (rUnitₖ {G = H} (2 + n)))) (snd (idEquiv _)))

        module Given (c₀ : Connected (K →∙ Z)) (s₀ : isGroupoid (K →∙ Z))
          (x₀ : Connected (typ B → R →∙ Z))
          (i : Component D.left) (o : Component D.right)
          (regular : isEquiv (A.At.A.W.compare (EM∙ H n))) where
          private
            y : Y ≡ Ω Z
            y = EM≃ΩEM+1∙ (suc n)
            module E = ResidualColumn.For.With.Verify X c K μ t v link Z c₀ s₀ x₀
              (subst (λ J → Component (C.Into.left J)) y i)
              (subst (λ J → Component (C.Into.right J)) y o)
              (subst (λ J → isEquiv (A.At.A.W.compare J))
                (EM≃ΩEM+1∙ n ∙ cong Ω y) regular) using (equivalence; small)
            module Check = V.Target.Check Z (suc n) (hLevelEM H (2 + n)) E.small E.equivalence
              using (test)

          abstract
            test : isEquiv (λ (a : T →∙ Z) → a ∘∙ u)
            test = Check.test (isHomogeneousEM (2 + n)) op (rUnitₖ (2 + n)) left right

private module WordRepresentative where
  -- An integral representative for the diagonal of a word class.
  -- The varying pointed map is determined on one-letter words by the
  -- range of Freudenthal. No choice of coefficients enters the answer.
  open import Cubical.Foundations.HLevels
  open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
  open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
  open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
  open import Cubical.HITs.Susp using (Susp∙; toSusp; ΩSuspAdjointIso)
  import Cubical.HITs.SetTruncation as ST
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Homotopy.Connected using (isConnectedFun; isConnected; module elim)
  open import Cubical.ZCohomology.Base using (coHomK-ptd; coHomK)
  open import StemSeven.JamesPowers using (mul; represented)
  import PowerLoop
  import WordSections

  module On (X Y Z : Pointed₀) (n : ℕ)
    (letters : isConnectedFun n (toSusp X))
    (level : isOfHLevel n (Z →∙ Ω Y))
    (input : Z →∙ (X →∙ Ω Y ∙)) where
    R = Susp∙ (typ X)
    B = Ω R
    U = typ B
    adj : typ Z → R →∙ Y
    adj z = Iso.fun ΩSuspAdjointIso (fst input z)

    private
      at-zero : adj (pt Z) ≡ const∙ _ _
      at-zero = cong (Iso.fun ΩSuspAdjointIso) (snd input) ∙ trivial
        where
        open import Cubical.HITs.Susp using (north; south; merid)
        trivial : Iso.fun ΩSuspAdjointIso (const∙ X (Ω Y)) ≡ const∙ _ _
        fst (trivial i) north = pt Y
        fst (trivial i) south = pt Y
        fst (trivial i) (merid x j) = pt Y
        snd (trivial i) = refl

      at : U → Z →∙ Ω Y
      fst (at b) z = fst (Ω→ (adj z)) b
      snd (at b) = cong (λ f → fst (Ω→ f) b) at-zero ∙ snd (Ω→ (const∙ R Y))

      letter : (x : typ X) (z : typ Z) → fst (at (toSusp X x)) z ≡ fst (fst input z) x
      letter x z = cong (λ f → fst f x) (Iso.ret ΩSuspAdjointIso (fst input z))

    abstract
      read : (out : U → Z →∙ Ω Y)
        (unit : (x : typ X) (z : typ Z) → fst (out (toSusp X x)) z ≡ fst (fst input z) x)
        (w : U) (z : typ Z) → fst (Ω→ (adj z)) w ≡ fst (out w) z
      read out unit w z = cong (λ g → fst (g w) z) (isoFunInjective
        (elim.isIsoPrecompose (toSusp X) n (λ _ → (Z →∙ Ω Y) , level) letters)
        at out (funExt λ x → →∙Homogeneous≡ (isHomogeneousPath _ _)
          (funExt λ y → letter x y ∙ sym (unit x y))))

  module Multiple (m : ℕ) (X Z : Pointed₀) (n : ℕ)
    (letters : isConnectedFun n (toSusp X))
    (level : isOfHLevel n (Z →∙ Ω (coHomK-ptd (2 + m))))
    (e : Z →∙ (X →∙ coHomK-ptd (suc m) ∙)) where
    module P = PowerLoop.At m using (X; Y; linear; times; σ)
    K = P.Y
    R = Susp∙ (typ X)
    B = Ω R
    U = typ B
    module D = On X K Z n letters level (post∘∙ X P.σ ∘∙ e) using (adj; read)
    module At (a : U → typ Z) (b : B →∙ P.X) where
      t : U → R →∙ K
      t w = D.adj (a w)
      v : B →∙ Ω K
      v = P.σ ∘∙ b

      module Using (c : isConnected 3 U) where
        module W = WordSections.On B (Ω K) c (R →∙ K) Ω→
        abstract
          link : (j : ℕ) (out : U → Z →∙ P.X)
            (unit : (x : typ X) (z : typ Z) → fst (out (toSusp X x)) z ≡ fst (fst e z) x)
            (relation : ST.∣ (λ w → fst (out w) (a w)) ∣₂ ≡ mul (suc j) ST.∣ fst b ∣₂)
            → T.∥ W.compare t ≡ Ω→ (P.times j) ∘∙ v ∥₁
          link j out unit relation = T.map (→∙Homogeneous≡ (isHomogeneousPath _ _))
            (Iso.fun ST.PathIdTrunc₀Iso
              (cong ST.∣_∣₂ (funExt λ w → D.read (λ z → P.σ ∘∙ out z)
                (λ x y → cong (fst P.σ) (unit x y)) w (a w))
               ∙ cong (ST.map (λ f x → fst P.σ (f x)))
                 (relation ∙ represented (suc m) (suc j) (fst b))
               ∙ cong ST.∣_∣₂ (funExt λ w → P.linear j (fst b w))))

open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Nat using (isSetℕ; module PlusBis)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (toSusp; toSuspPointed)
import Cubical.HITs.James.Base as J
import Cubical.HITs.Truncation as T
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath; isConnectedSubtr)
open import Cubical.ZCohomology.Base using (coHomK-ptd; coHom)
open import Cubical.ZCohomology.GroupStructure using (rUnitₖ)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣_)
open import Cubical.ZCohomology.RingStructure.GradedCommutativity using (gradedComm-⌣)
open import Cubical.ZCohomology.Properties using (isOfHLevel↑∙; Kn≃ΩKn+1∙)
open import Cubical.Foundations.HLevels using (isOfHLevel)
import WordColumns

commute : {A : Type₀} (x y : coHom 4 A) → x ⌣ y ≡ y ⌣ x
commute {A} x y = gradedComm-⌣ 4 4 x y
  ∙ cong (λ p → subst (λ n → coHom n A) p (y ⌣ x)) (isSetℕ _ _ (PlusBis.+'-comm 4 4) refl)
  ∙ transportRefl _

module C = WordColumns.At 0 commute
module W = C.F.W.W
module P = C.P
module F = C.F
open C using (word)
module Step = C.Step (C.step 3)
X = S₊∙ 3
S = S₊∙ 4
R = S₊∙ 5
B = Ω R
U = typ B
Z = coHomK-ptd 16
Y = coHomK-ptd 20
K = coHomK-ptd 21
c : isConnected 5 U
c = isConnectedPath 5 (sphereConnected 5) _ _

a : U → typ Z
a x = P.power 3 (word x)
b : B →∙ Y
fst b x = P.power 4 (word x)
snd b = cong (P.power 4) (cong word (sym (snd (toSuspPointed S))) ∙ W.one (pt S) ∙ sym (J.unit J.[]))

private
  level : isOfHLevel 6 (Z →∙ Ω K)
  level = subst (λ Y → isOfHLevel 6 (Z →∙ Y)) (Kn≃ΩKn+1∙ {n = 20}) (isOfHLevel↑∙ 4 15)
  u : U → typ (coHomK-ptd 4)
  u w = P.linear (word w)
  out : U → Z →∙ Y
  fst (out w) = Step.pair (u w)
  snd (out w) = Step.nil (u w)
  unit : (x : S₊ 4) (z : typ Z) → fst (out (toSusp S x)) z ≡ fst (fst (fst Step.e) z) x
  unit x z = cong (λ p → Step.pair p z) (cong P.linear (W.one x) ∙ rUnitₖ 4 T.∣ x ∣ₕ) ∙ sym (Step.align x z)

module D = WordRepresentative.Multiple 19 S Z 6 F.letters level (≃∙map Step.e)
module L = D.At a b
open L using (t; v) public
μ∙ = D.P.times 4
module H = ExceptionalGraph.At X c K μ∙

Link = H.A.At.A.W.compare K t ≡ Ω→ μ∙ ∘∙ v

abstract
  exists : PT.∥ Link ∥₁
  exists = L.Using.link (isConnectedSubtr 3 2 c) 4 out unit Step.relation
