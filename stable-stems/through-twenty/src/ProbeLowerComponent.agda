{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeLowerComponent where

-- Equality in the relative component, including the comparison
-- on W′. The same homotopy also works after any fixed rotation.

open import Cubical.Foundations.Prelude

private module ProbeFullMotion where
  -- Keep the simultaneous action on W and its restriction to W′.
  -- Only the first and fourth entries of the rotation can differ.
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.GroupoidLaws using (assoc; cong-∙)
  open import Cubical.Data.Sigma using (_×_)
  import Cubical.HITs.PropositionalTruncation as T
  open import StableTower using (T₁₂)
  open import ProbeFrontMotion using (act; w₀; u)
  open import ProbeMatchRule using (Move)
  open import ProbeProjectiveRestriction using (W′)
  import ProbeFrontPath
  import ProbeFrontMotion

  private
    abstract
      combine : {X Y : Type} {x y : X} {z : Y} (f : X → Y) (r : x ≡ x)
        (p q : x ≡ y) (a b : f y ≡ z) → r ∙ q ≡ p → a ≡ b →
        cong f r ∙ (cong f q ∙ b) ≡ cong f p ∙ a
      combine f r p q a b h k = assoc _ _ _
        ∙ cong₂ _∙_ (sym (cong-∙ f r q) ∙ cong (cong f) h) (sym k)

  open import Cubical.Data.Bool using (Bool)
  open import PointwiseAdem using (E)
  open import R43Fold using (scale)
  open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺)
  open import ProbeFrontCore using (Vector; module At-point)
  open import ProbeFrontInput using (s; module Frame)
  open import ProbeMatchRule using (module By; module Along)
  open import ProbeMatchClasses using (χ)
  open import ProbeWideMark using (W; to-U)
  open import ProbeWideTail using (line)
  open import ProbeFrontMotion using (motion)
  import ProbeFrontEffect

  Extra = typ W → E 58
  large : Move → Bool → Extra → typ W → Vector
  large m b d w = scale 50 (Sq⁺ 47 3 (fst χ w)) b , By.m4 m x , By.m5 m x , d w
    where x = fst to-U w
  step : Move → Bool → Extra → (w : typ W) → fst s (fst to-U w) ≡ fst s (fst to-U w)
  step m b d w = At-point.shift (fst s (fst to-U w)) (large m b d w)

  module Over (t : T₁₂) where
    module A = ProbeFrontPath.Over t using (Match; Chosen; Data; module M; module F; key; suffix; fixed)
    open A using (Match; Chosen; Data; key)
    open ProbeFrontEffect.Over t using (Source; compare; Effect)
    module F = Frame A.M.N.line using (module S; route; accept; delta)
    Full : Source → Source → Move → Bool → Extra → Type
    Full a c m b d = (w : typ W) → cong (fst key) (step m b d w) ∙ compare c w ≡ compare a w
    Joint : Source → Source → Type
    Joint a c = Σ[ m ∈ Move ] Effect a c m × (Σ[ b ∈ Bool ] Σ[ d ∈ Extra ] Full a c m b d)

    private
      module Work (p q : Match) (a c : Data) (i : Chosen p) (j : Chosen q) where
        module V = Along A.M.N.line p q using (Data; obtain; module A)
        d : Extra
        d w = V.A.d6 (fst line w)
        abstract
          both : (m : Move) → V.Data m → A.suffix a ≡ A.suffix c → Joint (p , i , a) (q , j , c)
          both m ((b , r) , e , x , y , z) h = m , small , b , d , big
            where
            short : (w : typ W′) → F.delta (w₀ w) p q ≡ motion m (u w)
            short w t = e w t , x (w₀ w) t , y (w₀ w) t , z w t
            wide : (w : typ W) → F.delta w p q ≡ large m b d w
            wide w t = r w t , x w t , y w t , d w
            small : Effect (p , i , a) (q , j , c) m
            small w = combine (fst key) (act m (u w))
              (F.route p (w₀ w)) (F.route q (w₀ w)) (A.suffix a (w₀ w)) (A.suffix c (w₀ w))
              (F.S.With.apply (w₀ w) (F.accept (w₀ w)) p q _ (short w)) (λ t → h t (w₀ w))
            big : Full (p , i , a) (q , j , c) m b d
            big w = combine (fst key) (step m b d w) (F.route p w) (F.route q w) (A.suffix a w) (A.suffix c w)
              (F.S.With.apply w (F.accept w) p q _ (wide w)) (λ t → h t w)
    abstract
      obtain : (a b : Source) → T.∥ Joint a b ∥₁
      obtain (p , h , a) (q , k , c) = T.map2 (λ { (m , v) → Work.both p q a c h k m v })
        (Along.obtain A.M.N.line p q (A.M.same p q h k)) (A.fixed a c)

private module ProbeLowerComparison where
  -- One simultaneous change of the comparison paths. The small test
  -- determines entries 2 and 3. On the full test we retain the extra
  -- term measured by the projective class w.

  open import Cubical.Foundations.Pointed
  open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)

  private module ProbeFullResidual where
    -- The surviving term is Sq⁴ Sq³ χ. By Adem and the fifth
    -- comparison it is the restriction of the distinguished class w.

    private module ProbeFullDifference where
      -- The sixth entry is absent from the word. Keeping the two
      -- middle entries equal leaves exactly Sq⁴ of the change in entry 3.
      open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit)
      open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
      open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (lUnitₖ)
      open import Cubical.Homotopy.EilenbergMacLane.Properties using (EM→ΩEM+1→EM-gen)
      open import PointwiseAdem using (E; add)
      open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺)
      open import ProbeFrontCore using (L; module At-point)
      open import ProbeFrontIdentity using (word)
      import EMTrackClass
      import EMTrackOrigin
      import EMTrackSplitting
      import SqFreeLoops

      module D = EMTrackClass.At ℤ/2 53 using (δ; suffix; prefix; same)
      open EMTrackOrigin.At 49 using (turn; idle)
      private
        sum : {x y : E 55} → x ≡ x → y ≡ y → add 55 x y ≡ add 55 x y
        sum p q i = add 55 (p i) (q i)
        abstract
          exchange : {X Y : Type} (f g : X → Y) (e : (x : X) → f x ≡ g x)
            {u v : X} (p : u ≡ v) → cong f p ∙ e v ≡ e u ∙ cong g p
          exchange f g e {u} = J (λ v p → cong f p ∙ e v ≡ e u ∙ cong g p)
            (sym (lUnit (e u)) ∙ rUnit (e u))

          tracks : {x : E 51} (a : E 50) →
            EMTrackClass.At.δ ℤ/2 49 (turn x (0ₖ 50)) (turn x a) ≡ a
          tracks {x} a = cong (λ h → EMTrackClass.At.δ ℤ/2 49 h (turn x a)) (idle x)
            ∙ cong (SqFreeLoops.L.val 50) (sym (lUnit (turn x a))) ∙ EM→ΩEM+1→EM-gen 50 x a

          read : {x : E 51} {y : E 52} {z : E 53} (a : E 50) (p : y ≡ y) (q : z ≡ z) →
            let h = cong (Sq⁺ 53 2) q
                k = cong (Sq⁺ 52 3) p
                r = λ (t : E 50) → cong (Sq⁺ 51 4) (turn x t)
                at = λ (t : E 50) → sum h (sum k (r t))
            in D.δ (at (0ₖ 50)) (at a) ≡ Sq⁺ 50 4 a
          read {x} {y} {z} a p q =
            EMTrackSplitting.Over.total 53 h h (j (0ₖ 50)) (j a)
            ∙ cong₂ (add 54) (D.same h)
              (EMTrackSplitting.Over.total 53 k k (r (0ₖ 50)) (r a)
              ∙ cong₂ (add 54) (D.same k)
                (SqFreeLoops.At.tracks 50 4 (turn x (0ₖ 50)) (turn x a)
                 ∙ cong (Sq⁺ 50 4) (tracks {x = x} a)) ∙ lUnitₖ {G = ℤ/2} 54 _)
            ∙ lUnitₖ {G = ℤ/2} 54 _
            where
            h : Sq⁺ 53 2 z ≡ Sq⁺ 53 2 z
            h = cong (Sq⁺ 53 2) q
            k : Sq⁺ 52 3 y ≡ Sq⁺ 52 3 y
            k = cong (Sq⁺ 52 3) p
            r : E 50 → Sq⁺ 51 4 x ≡ Sq⁺ 51 4 x
            r = λ (t : E 50) → cong (Sq⁺ 51 4) (turn x t)
            j : E 50 → add 55 (Sq⁺ 52 3 y) (Sq⁺ 51 4 x) ≡ add 55 (Sq⁺ 52 3 y) (Sq⁺ 51 4 x)
            j = λ (t : E 50) → sum k (r t)

      module On (f : typ L → E 55) (α : (l : typ L) → f l ≡ word l) where
        abstract
          difference : (s : typ L) (a : E 50) (b : E 51) (c : E 52) (d d′ : E 58) →
            D.δ (cong f (At-point.shift s (0ₖ 50 , b , c , d)))
                (cong f (At-point.shift s (a , b , c , d′))) ≡ Sq⁺ 50 4 a
          difference s a b c d d′ = sym (D.suffix (cong f p) (cong f q) (α s))
            ∙ cong₂ D.δ (exchange f word α p) (exchange f word α q)
            ∙ D.prefix (α s) (cong word p) (cong word q)
            ∙ read {x = At-point.a3 s} {y = At-point.a4 s} {z = At-point.a5 s} a
              (EMTrackOrigin.At.turn 50 (At-point.a4 s) b) (EMTrackOrigin.At.turn 51 (At-point.a5 s) c)
            where
            p q : s ≡ s
            p = At-point.shift s (0ₖ 50 , b , c , d)
            q = At-point.shift s (a , b , c , d′)

    open import Cubical.Data.Bool using (Bool; false; true)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙)
    open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙)
    open import AdamsTerms using (module At)
    open import SuspendedProjectiveClass using (K)
    open IsGroupHom

    open import PointwiseAdem using (E; add)
    open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺; Sq⁺-zero)
    open import PointwiseAdemNormalForm using (adem)
    open import ProbeFrontCore using (L)
    open import ProbeFrontIdentity using (word)
    open import ProbeFrontInput using (s)
    open import ProbeFrontMotion using (act)
    open ProbeFullMotion using (Extra; step)
    open import ProbeMatchRule using (Move; module By)
    open import ProbeMatchClasses using (χ)
    open import ProbeWideMark using (W; to-U; π)
    open import TowerProbe using (G)
    open import ProbeR43Primary using (source)
    open import FibreBinaryBoundary using (scale)

    import ProbeInputAlong
    import ProbeProjectiveCoordinates as C
    import ProbeColumnAdem as B
    import R43Fold as R
    import EMTrackClass

    module A = EMTrackClass.At ℤ/2 53 using (class; pointed; module On)
    module D = A.On W using (difference)
    abstract
      four-three : (x : E 47) → Sq⁺ 50 4 (Sq⁺ 47 3 x) ≡ Sq⁺ 49 5 (Sq⁺ 47 2 x)
      four-three = adem 47 4 3 tt

      residual : (b : Bool) → A.class W (λ w → Sq⁺ 50 4 (R.scale 50 (Sq⁺ 47 3 (fst χ w)) b)) ≡
        coHomFun∙ 54 source (scale G 54 C.w b)
      residual false = cong (A.class W) (funExt λ _ → Sq⁺-zero 50 4) ∙ A.pointed W (const∙ W (K 54))
        ∙ sym (pres1 (snd (coHomHom∙ 54 source)))
      residual true = cong (A.class W) (funExt λ w → four-three (fst χ w)
        ∙ sym (cong (Sq⁺ 53 1) (snd (snd (ProbeInputAlong.low (fst π w) (snd w))))
          ∙ B.first-four (Sq⁺ 47 2 (fst χ w))))
        ∙ A.pointed W ((Sq⁺∙ 53 1 ∘∙ (Sq⁺∙ 51 2 ∘∙ TowerProbe.v)) ∘∙ source)

    module On (f : typ L → E 55) (α : (l : typ L) → f l ≡ word l) where
      abstract
        reads : (m : Move) (b : Bool) (d : Extra) →
          D.difference (λ w → cong f (act m (fst to-U w))) (λ w → cong f (step m b d w)) ≡
            coHomFun∙ 54 source (scale G 54 C.w b)
        reads m b d = cong (A.class W) (funExt λ w →
          ProbeFullDifference.On.difference f α (fst s (fst to-U w))
            (R.scale 50 (Sq⁺ 47 3 (fst χ w)) b) (By.m4 m (fst to-U w)) (By.m5 m (fst to-U w))
            (By.m6 m (fst to-U w)) (d w)) ∙ residual b

  open import Cubical.Data.Bool using (Bool)
  open import Cubical.Data.Sigma using (_×_; Σ-syntax)
  open import Cubical.Data.Unit using (tt)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙; _+ₕ∙_)
  open import StableTower using (T₁₂)
  open import ChosenProbe using (reads)
  open import PointwiseProbeNull using (module P)
  open import ProbeFrontCore using (L)
  open import ProbeMatchRule using (Move)
  open import ProbeProjectiveRestriction using (restrict)
  open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
  import ProbeLowerTests as Low
  module Full = ProbeFullMotion

  import ProbeLowerMeasurements
  open import FibreBinaryBoundary using (scale)
  open import TowerProbe using (G)
  import ProbeProjectiveCoordinates as C

  module Over (tower : T₁₂) where
    open ProbeLowerMeasurements.Over tower using (Source; compare; change; Effect; Input; Good; f; key;
      module Between; module A; module T₂; module T₃; module T₄; a₂; a₃; a₄; v₂; v₃; v₄)
    module F = Full.Over tower using (Joint; Full; obtain)
    module On (p q : Source) (v z : Input) (l : Good (compare p) v) (r : Good (compare q) z) where
      module Using (m : Move) (small : Effect p q m) (t : Bool) (d : Full.Extra) (big : F.Full p q m t d) where
        open Between m v z
        private
          module B₂ = T₂.Compare (compare p) (compare q) (a₂ v) (a₂ z) (change m) using (restrict)
          module B₃ = T₃.Compare (compare p) (compare q) (a₃ v) (a₃ z) (change m) using (restrict)
          module B₄ = T₄.Compare (compare p) (compare q) (a₄ v) (a₄ z) (change m) using (full)
          abstract
            fourth : v₄ (compare q) z ≡ v₄ (compare p) v +ₕ∙ (Low.R 54 δ₄ +ₕ∙ Low.S 54 (scale G 54 C.w t))
            fourth = B₄.full (λ w → cong (fst key) (Full.step m t d w)) big
              ∙ cong (v₄ (compare p) v +ₕ∙_) (cong (Low.R 54 δ₄ +ₕ∙_)
                (ProbeFullResidual.On.reads f (fst (fst (fst l))) m t d))

        abstract
          same : SqRed⁺ 53 2 δ₃ ≡ 0ₕ∙ 55 → Equal
          same e = Low.second (v₂ (compare p) v) (v₂ (compare q) z) δ₂
            (fst (snd l)) (fst (snd r)) (B₂.restrict restrict small) ,
            Low.Compare.complete (v₃ (compare p) v) (v₃ (compare q) z)
              (v₄ (compare p) v) (v₄ (compare q) z) δ₃ δ₄ t
              (snd (snd l)) (snd (snd r)) e (B₃.restrict restrict small) fourth
              (A.compare m (a₄ v) (a₄ z) (fst l) (fst r))

      Aligned = Σ[ m ∈ Move ] Effect p q m × Between.Equal m v z
      abstract
        obtain : ((m : Move) → SqRed⁺ 53 2 (Between.δ₃ m v z) ≡ 0ₕ∙ 55) → T.∥ Aligned ∥₁
        obtain e = T.map (λ { (m , a , t , d , b) → m , a , Using.same m a t d b (e m) }) (F.obtain p q)

private module RelativeTrackPath where
  -- A path in the relative space of three simultaneous nullhomotopies.
  -- The comparison to a fixed target is remembered on the test V.
  open import Cubical.Data.Sigma using (_×_)

  module Along {U V X A B C : Type} (j : V → U) (x : U → X) (y : V → X)
    (f : X → A) (g : X → B) (h : X → C) (a : A) (b : B) (c : C) where
    Tracks : X → Type
    Tracks i = (f i ≡ a) × (g i ≡ b) × (h i ≡ c)
    Input = (u : U) → Tracks (x u)
    Relative = Σ[ t ∈ (U → Σ X Tracks) ] ((v : V) → fst (t (j v)) ≡ y v)
    Path-to = (v : V) → x (j v) ≡ y v
    pair : Path-to → Input → Relative
    pair p d = (λ u → x u , d u) , p
    module With (m : (u : U) → x u ≡ x u) (d : Input) where
      start : Input
      start u = (cong f (m u) ∙ fst (d u)) , (cong g (m u) ∙ fst (snd (d u))) , (cong h (m u) ∙ snd (snd (d u)))
      via : Path-to → Path-to
      via q v = m (j v) ∙ q v
      abstract
        move : (q : Path-to) → pair (via q) start ≡ pair q d
        move q i = (λ u → m u i ,
          compPath-filler' (cong f (m u)) (fst (d u)) (~ i) ,
          compPath-filler' (cong g (m u)) (fst (snd (d u))) (~ i) ,
          compPath-filler' (cong h (m u)) (snd (snd (d u))) (~ i)) ,
          λ v → compPath-filler' (m (j v)) (q v) (~ i)

        join : (p q : Path-to) → ((v : V) → m (j v) ∙ q v ≡ p v) → pair p start ≡ pair q d
        join p q e = cong (λ z → pair z start) (sym (funExt e)) ∙ move q

open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
open import StableTower using (T₁₂)
open import SuspendedProjectiveClass using (K)
open import ChosenProbe using (reads)
open import ProbeWideMark using (to-U)
open import PointwiseProbeNull using (module P)
open P using (U⁺)
open import ProbeFrontCore using (L)
open import ProbeMatchRule using (Move)
open import ProbeProjectiveRestriction using (restrict)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
import ProbeLowerTests as Low
import ProbeLowerMeasurements

import ProbeEarlyPair
import EMTrackComponents

open import ProbeRotationColumns using (M)
open import HopfInvariantOne.Geometry.CircleSuspensionStability using (cup-loop)

module Over (tower : T₁₂) where
  open ProbeLowerMeasurements.Over tower using (Source; Comparison; compare; change; Effect; Input; Good; k; F; β; tail;
    module Between; Middle; moved; f₂; f₃; f₄; a₂; a₃; a₄)
  open ProbeEarlyPair.Over tower using (Lower; Small; Pair; sample)
  base : Input → Lower
  base a u = fst k u , a u
  pair : Comparison → Input → Pair
  pair p a = sample (base a) p
  post : (U⁺ →∙ M) → Pair → Pair
  post r (a , p) = (λ u →
    let m = fst r u
        x = snd (a u)
    in fst (a u) ,
       (fst x ∙ sym (cup-loop 52 (fst m))) ,
       (fst (snd x) ∙ sym (cup-loop 53 (fst (snd m)))) ,
       (snd (snd x) ∙ sym (cup-loop 54 (snd (snd m))))) , p

  module At (m : Move) (v z : Input) where
    open Between m v z
    abstract
      paths : Equal → T.∥ v ≡ moved m z ∥₁
      paths (e , h , s) = T.map2 build
        (EMTrackComponents.At.complete ℤ/2 51 U⁺ (a₂ v) (a₂ (moved m z)) e)
        (T.map2 _,_ (EMTrackComponents.At.complete ℤ/2 52 U⁺ (a₃ v) (a₃ (moved m z)) h)
          (EMTrackComponents.At.complete ℤ/2 53 U⁺ (a₄ v) (a₄ (moved m z)) s))
        where
        build : a₂ v ≡ a₂ (moved m z) → ((a₃ v ≡ a₃ (moved m z)) × (a₄ v ≡ a₄ (moved m z))) → v ≡ moved m z
        build p r i u = p i u , fst r i u , snd r i u

  private
    abstract
      join : (p q : Source) (m : Move) (h : Effect p q m) (z : Input) →
        pair (compare p) (moved m z) ≡ pair (compare q) z
      join p q m h z = RelativeTrackPath.Along.With.join
        (λ v → fst to-U (fst restrict v)) (fst k) (λ v → fst β (fst tail (fst restrict v)))
        f₂ f₃ f₄ (pt (K 53)) (pt (K 54)) (pt (K 55)) (change m) z
        (λ v → compare p (fst restrict v)) (λ v → compare q (fst restrict v)) h

  private
    abstract
      stitch : {I A : Type} (f : I → A) (u v : I) (w : A) → T.∥ u ≡ v ∥₁ →
        f v ≡ w → T.∥ f u ≡ w ∥₁
      stitch f u v w e h = T.map (λ p → cong f p ∙ h) e

  module On (p q : Source) (v z : Input) (l : Good (compare p) v) (r : Good (compare q) z) where
    module D = ProbeLowerComparison.Over.On tower p q v z l r using (Aligned; obtain)
    abstract
      help : D.Aligned → T.∥ pair (compare p) v ≡ pair (compare q) z ∥₁
      help (m , a , b) = stitch {I = Input} {A = Pair} (pair (compare p)) v (moved m z)
        (pair (compare q) z) (At.paths m v z b) (join p q m a z)

      same : ((m : Move) → SqRed⁺ 53 2 (Between.δ₃ m v z) ≡ 0ₕ∙ 55) →
        T.∥ pair (compare p) v ≡ pair (compare q) z ∥₁
      same e = T.rec T.squash₁ help (D.obtain e)

  open On public using (same)
