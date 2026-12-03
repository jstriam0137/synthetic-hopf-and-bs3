{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.ExteriorNormalizedWords where

-- Reduced bar words have a nonempty squarefree mask in every internal
-- slot. Their actual free modules embed in the genuine tensor bar
-- presentation, with an explicit linear retraction that discards any
-- word containing an empty internal mask.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Data.Bool.Properties using (isSetBool; true≢false)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Maybe.Base using (Maybe; nothing; just)
open import Cubical.Data.Sigma using (_×_; ΣPathP)
open import Cubical.Data.Empty as Empty using ()
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module.Base
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import Cubical.Algebra.DirectSum.DirectSumHIT.UniversalProperty as UP
import HopfInvariantOne.Algebra.FreeModule as FM
import HopfInvariantOne.Algebra.DirectSumSelection as Selection
import HopfInvariantOne.Algebra.ExteriorSquarefreeBasis as Squarefree
import HopfInvariantOne.Algebra.ExteriorSquarefreeProduct as Product
import HopfInvariantOne.Algebra.ExteriorBarPresentation as Presentation

module Construction (n : ℕ) where
  module P = Presentation.Construction n

  Word : ℕ → Type₀
  Word zero = Unit
  Word (suc q) = Product.Nonempty n × Word q

  forget : (q : ℕ) → Word q → P.Word q
  forget zero tt = tt
  forget (suc q) (a , w) = a .fst , forget q w

  private
    maskAt : (m : Squarefree.Mask n) (b : Bool) → Product.isEmpty n m ≡ b → Maybe (Product.Nonempty n)
    maskAt m false same = just (m , same)
    maskAt m true same = nothing

    mask : Squarefree.Mask n → Maybe (Product.Nonempty n)
    mask m = maskAt m (Product.isEmpty n m) refl

    mask-nonempty : (a : Product.Nonempty n) → mask (a .fst) ≡ just a
    mask-nonempty (m , nonempty) = cases (Product.isEmpty n m) refl
      where
      cases : (b : Bool) (same : Product.isEmpty n m ≡ b) → maskAt m b same ≡ just (m , nonempty)
      cases false same = cong (λ p → just (m , p)) (isSetBool _ _ same nonempty)
      cases true same = Empty.rec (true≢false (sym same ∙ nonempty))

    pairMaybe : ∀ {A B : Type₀} → Maybe A → Maybe B → Maybe (A × B)
    pairMaybe nothing b = nothing
    pairMaybe (just a) nothing = nothing
    pairMaybe (just a) (just b) = just (a , b)

  parse : (q : ℕ) → P.Word q → Maybe (Word q)
  parse zero tt = just tt
  parse (suc q) (m , w) = pairMaybe (mask m) (parse q w)

  parse-forget : (q : ℕ) (w : Word q) → parse q (forget q w) ≡ just w
  parse-forget zero tt = refl
  parse-forget (suc q) (a , w) = cong₂ pairMaybe (mask-nonempty a) (parse-forget q w)

  module At (q : ℕ) where
    private
      module F = FM.Construction P.R (Word q)
      module S = Selection.Construction (Word q) (λ _ → Ring→AbGroup P.R)
      module T = Selection.Construction (P.Word q) (λ _ → Ring→AbGroup P.R)
      module RS = RingStr (P.R .snd)
      module GS = AbGroupStr (F.Group .snd)

    open F using (Free; Group; generator; inclusion; scalar) public

    include : AbGroupHom Group (P.Free.Group q)
    include = UP.⊕HIT→H-hom (Word q) S.Carrier S.structure (P.Free.Group q)
      (λ w → P.Free.inclusion q (forget q w))

    private
      component : Maybe (Word q) → AbGroupHom (Ring→AbGroup P.R) Group
      component nothing = trivGroupHom
      component (just w) = inclusion w

    extract : AbGroupHom (P.Free.Group q) Group
    extract = UP.⊕HIT→H-hom (P.Word q) T.Carrier T.structure Group (λ w → component (parse q w))

    selected : (w : Word q) (r : P.R .fst)
      → extract .fst (P.Free.inclusion q (forget q w) .fst r) ≡ inclusion w .fst r
    selected w r = cong (λ m → component m .fst r) (parse-forget q w)

    excluded : (w : P.Word q) → parse q w ≡ nothing → (r : P.R .fst)
      → extract .fst (P.Free.inclusion q w .fst r) ≡ GS.0g
    excluded w same r = cong (λ m → component m .fst r) same

    private
      include-scalar : (r : P.R .fst) (x : Free .fst)
        → include .fst (scalar r .fst x) ≡ P.Free.scalar q r .fst (include .fst x)
      include-scalar r = S.hom-agreement (P.Free.Group q)
        (compGroupHom (scalar r) include) (compGroupHom include (P.Free.scalar q r)) (λ w a → refl)

      component-scalar : (m : Maybe (Word q)) (r a : P.R .fst)
        → component m .fst (RS._·_ r a) ≡ scalar r .fst (component m .fst a)
      component-scalar nothing r a = sym (IsGroupHom.pres1 (scalar r .snd))
      component-scalar (just w) r a = refl

      extract-scalar : (r : P.R .fst) (x : P.Free.Free q .fst)
        → extract .fst (P.Free.scalar q r .fst x) ≡ scalar r .fst (extract .fst x)
      extract-scalar r = T.hom-agreement Group
        (compGroupHom (P.Free.scalar q r) extract) (compGroupHom extract (scalar r))
        (λ w a → component-scalar (parse q w) r a)

    include-linear : LeftModuleHom Free (P.Free.Free q)
    include-linear = FM.Maps.fromAdditive P.R include include-scalar

    extract-linear : LeftModuleHom (P.Free.Free q) Free
    extract-linear = FM.Maps.fromAdditive P.R extract extract-scalar

    extract-include : (x : Free .fst) → extract .fst (include .fst x) ≡ x
    extract-include = S.hom-agreement Group (compGroupHom include extract) idGroupHom selected

    include-injective : {x y : Free .fst} → include .fst x ≡ include .fst y → x ≡ y
    include-injective {x} {y} same = sym (extract-include x) ∙ cong (extract .fst) same ∙ extract-include y
