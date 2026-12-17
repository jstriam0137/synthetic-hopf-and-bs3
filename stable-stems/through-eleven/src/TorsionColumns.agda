{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TorsionColumns where

-- An equivalence through degree n controls all loops of the
-- suspension comparison in degree n+1.
open import Cubical.Foundations.Prelude hiding (comp)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Functions.Embedding using (isEmbedding; isEquiv→isEmbedding; lCancelEmbedding; isEmbedding-∘)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-suc)
open import Cubical.HITs.Bouquet.Base
import Cubical.HITs.SetTruncation as S
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; hLevelEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom≅coHomRed)
open import Cubical.Foundations.GroupoidLaws using (cong-∙)
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.Truncation as T
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.HITs.Susp using (toSusp; Susp; Susp∙; north; south; merid)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedFun; module elim)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (Iso-EM-ΩEM+1)
import SuspensionRestriction as R
open import PointedEmbedding using (based-embedding)
open import BouquetComparison using (pack; packing)
import CohomologyEmbedding as C

private
  forget : (X : Pointed₀) (A : AbGroup ℓ-zero) (n : ℕ) →
    S.∥ X →∙ EM∙ A (suc n) ∥₂ ≃ S.∥ (typ X → EM A (suc n)) ∥₂
  forget X A n = invEquiv (fst (coHom≅coHomRed n A X))

  set-map : {X Y : Type₀} (f : X → Y) → isEquiv f → S.∥ X ∥₂ ≃ S.∥ Y ∥₂
  set-map f e = isoToEquiv (S.setTruncIso (equivToIso (f , e)))

  constant-on : {X Z : Type₀} → isSet Z → (g : Bouquet X → Z) → (z : Bouquet X) → g base ≡ g z
  constant-on c g base = refl
  constant-on c g (loop x i) = isProp→PathP (λ j → c (g base) (g (loop x j))) refl refl i

open import Cubical.Data.Sigma using (ΣPathIsoPathΣ; Σ-cong-equiv-fst)
open import PointedEmbedding using (pull)
open import TorsionSections using (Loops)
import TorsionRestriction
import TripleEM
import SuspensionColumns as Columns

private
  pull-loops : {A B : Type₀} (f : A → B) (P : B → Type₀) →
    Loops f → Loops (pull f P)
  pull-loops {A} {B} f P e u = snd (compEquiv
    (isoToEquiv (invIso (ΣPathIsoPathΣ {A = λ _ → A} {B = λ _ → P ∘ f} {x = u} {y = u})))
    (compEquiv (Σ-cong-equiv-fst {B = λ p → PathP (λ i → P (p i)) (snd u) (snd u)}
      (cong f , e (fst u)))
      (isoToEquiv (ΣPathIsoPathΣ {A = λ _ → B} {B = λ _ → P}
        {x = pull f P u} {y = pull f P u}))))

module For (X : Pointed₀) (V : Type₀) (connected : isConnected 3 V)
  (h : typ (Ω (Susp∙ (typ X))) → V) (A : AbGroup ℓ-zero) where
  open R.On X V connected using (U; module Extend)
  open Columns.For X V connected using (Index; map; module Represent)
  open Columns.For.On X V connected h A using (module P; Below; column)
  module D = TorsionRestriction.On A
  module L = TripleEM.On A

  -- Level zero is independent of h. The spaces of indices do not
  -- need to be sets or even connected.
  private
    base-iso : Iso (Bouquet Index → EM A 0) (Bouquet U → EM A 0)
    Iso.fun base-iso = P.R 0
    Iso.inv base-iso g _ = g base
    Iso.sec base-iso g = funExt (constant-on (hLevelEM A 0) g)
    Iso.ret base-iso g = funExt (constant-on (hLevelEM A 0) g)

    module Degree (n : ℕ) where
      module M = Represent A n h
      input = compEquiv (set-map M.input M.inputs) (forget (Bouquet∙ Index) A n)
      output = compEquiv (set-map M.output M.outputs) (forget (Bouquet∙ U) A n)

      natural : P.H (suc n) ∘ fst input ≡ fst output ∘ column n
      natural = funExt (S.elim (λ _ → S.isSetPathImplicit) λ t →
        cong S.∣_∣₂ (cong fst (M.square t)))

      iso-column : isEquiv (column n) → isEquiv (P.H (suc n))
      iso-column e = rCancelIsEquiv (P.H (suc n)) (fst input)
        (subst isEquiv (sym natural) (snd (compEquiv (column n , e) output))) (snd input)

  private
    all : (n : ℕ) → Below n → P.All (suc n)
    all zero e = isoToIsEquiv (S.setTruncIso base-iso) , Degree.iso-column 0 e
    all (suc n) (p , e) = all n p , Degree.iso-column (suc n) e

  module At (n : ℕ) where
    private
      module M = Represent A (suc n) h
      module E = Extend A (suc n)
      module Q = D.At (suc n)

      pre : Below n → Loops M.pre
      pre p = pull-loops (P.R (suc (suc n))) (λ y → y base ≡ pt M.Z)
        (Q.loops (map h) (P.equivalence (suc n) (all n p)))

      comp : Below n → Loops (M.pre ∘ M.input)
      comp p x = snd (compEquiv (cong M.input , isEquiv→isEmbedding M.inputs x x)
        (cong M.pre , pre p (M.input x)))

      comp' : Below n → Loops (M.output ∘ E.compare h)
      comp' p = subst Loops (funExt M.square) (comp p)

    abstract
      loops : Below n → Loops (Extend.compare A (suc n) h)
      loops p x = lCancelIsEquiv (cong M.output) (cong (E.compare h)) (comp' p x)
        (isEquiv→isEmbedding M.outputs _ _)

  module Positive (n : ℕ) where
    private
      -- In positive successor degrees the basepoint equations for the
      -- triple on EM spaces reduce to reflexivity.
      m = suc (suc n)
      module E = Extend A m
      module Q = D.At (suc n)
      e = Iso-EM-ΩEM+1 {G = A} m
      triple = L.triple

      add : (x : EM A m) → Iso.fun e (triple m x) ≡ cong (triple (suc m)) (Iso.fun e x)
      add x = sym (CG.cong₂+₂ (suc n) p (cong₂ (CG._+ₖ_ {G = A} {n = suc m}) p p)
        ∙ cong (p ∙_) (CG.cong₂+₂ (suc n) p p) ∙ cong (p ∙_) (sym (EM→ΩEM+1-hom m x x))
        ∙ sym (EM→ΩEM+1-hom m x _))
        where
        open import Cubical.Homotopy.EilenbergMacLane.Properties using (EM→ΩEM+1-hom)
        import Cubical.Homotopy.EilenbergMacLane.GroupStructure as CG
        p = Iso.fun e x

      read : (f : typ X → EM A m) →
        E.read (triple m ∘ f) ≡ triple (suc m) ∘ E.read f
      read f i north = pt (EM∙ A (suc m))
      read f i south = pt (EM∙ A (suc m))
      read f i (merid x j) = add (f x) i j

      natural : (f : typ X → EM A m) (w : U) →
        E.extend (triple m ∘ f) w ≡ triple m (E.extend f w)
      natural f w = isoFunInjective e _ _ (Iso.sec e _
        ∙ cong₂ _∙_ (cong (λ r → cong r w) (read f)) (add (f (pt X)))
        ∙ sym (cong-∙ (triple (suc m)) (cong (E.read f) w) (Iso.fun e (f (pt X))))
        ∙ cong (cong (triple (suc m))) (sym (Iso.sec e (cong (E.read f) w ∙ Iso.fun e (f (pt X))))) ∙ sym (add (E.extend f w)))

    open import TorsionSections using (Kills)
    open import FibreCohomology using () renaming (pull to restrict)

    transform : (V → typ X → EM A m) → V → typ X → EM A m
    transform f v x = triple m (f v x)

    module Test (cols : Below (suc n)) (ann : Kills (E.compare h) transform) where
      private
        module R' = Q.Along h connected (λ v f z → E.extend f (fst z))
          (isOfHLevelΠ _ (λ _ → hLevelEM A m)) (triple m ∘_)
          (λ v f → funExt λ z → natural f (fst z))
        module Test' = R'.Test (At.loops (suc n) cols) ann
      abstract
        restriction : (v : V) (j : typ X → fiber h v) →
          ((x : typ X) → fst (j x) ≡ toSusp X x) →
          ((w : U) → E.extend (λ _ → pt (EM∙ A m)) w ≡ pt (EM∙ A m)) →
          Kills (restrict j (EM A (suc n))) (triple (suc n) ∘_)
        restriction v j triangle p = Test'.descend v (λ _ → pt (EM∙ A m))
          (funExt λ z → p (fst z)) j (subst isEmbedding (sym (funExt λ f → funExt λ x →
            cong (E.extend f) (triangle x) ∙ E.letter f x)) (isEquiv→isEmbedding (snd (idEquiv _))))
